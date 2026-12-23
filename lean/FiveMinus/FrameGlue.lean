module

public import FiveMinus.BookUnion
public import FiveMinus.Join

@[expose] public section

/-! Gluing two exposed boundaries preserves planar drawability. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u v
variable {k : ℕ} {W : Type u} {U : Type} {H : SimpleGraph (Fin k)} (o : Outside H W)
    {J : SimpleGraph (Fin k ⊕ U)}

theorem pairs_map_adj {A B : Type*} {e : Finset (Sym2 A)} (f : A → B)
    {x y : B} (h : s(x,y) ∈ pairs f e) (ne : x ≠ y) :
    ((components e).map f).Adj x y := by
  obtain ⟨p,hp,eq⟩ := (mem_pairs _ _ _).mp h
  induction p using Sym2.ind with
  | mk i j =>
    rcases Sym2.eq_iff.mp (show s(f i,f j) = s(x,y) from eq) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ne,i,j,⟨hp,fun e => ne (congrArg f e)⟩,rfl,rfl⟩
    · exact ⟨ne,j,i,⟨by change s(j,i) ∈ e; rwa [Sym2.eq_swap],fun e => ne (congrArg f e)⟩,rfl,rfl⟩

theorem Outside.join_le [Fintype W] (p : Insert k U) :
    o.joined p ≤ o.G.map Sum.inl ⊔ (components (p.eqs ∪ p.neqs)).map o.joinMap := by
  let : DecidableEq (W ⊕ U) := fun a b => Classical.propDecidable (a = b)
  intro x y h
  rcases mem_union.mp (show s(x,y) ∈ o.joinEq p ∪ o.joinNe p from h.1) with a | a
  · right
    apply pairs_map_adj _ _ h.ne
    obtain ⟨e,he,eq⟩ := (mem_pairs _ _ _).mp a
    exact (mem_pairs _ _ _).mpr ⟨e,mem_union_left _ he,eq⟩
  let : DecidableEq (W ⊕ U) := fun a b => instDecidableEqSum a b
  rcases mem_union.mp a with b | b
  · left
    obtain ⟨ne,i,j,ij,eq⟩ := pairs_map_adj _ b h.ne
    exact ⟨ne,i,j,mem_edgeFinset.mp ij.1,eq⟩
  · right
    apply pairs_map_adj _ _ h.ne
    obtain ⟨e,he,eq⟩ := (mem_pairs _ _ _).mp b
    exact (mem_pairs _ _ _).mpr ⟨e,mem_union_right _ he,eq⟩

namespace Book.Frame
variable (B : Frame.{u} o.G o.b) (A : Frame.{v} J Sum.inl)

def labelSum : B.points ⊕ A.points → W ⊕ U :=
  Sum.elim (Sum.inl ∘ B.label) (o.joinMap ∘ A.label)

theorem joinBranches (inj : Function.Injective o.b) :
    Branches (Layout.joined B.graph A.graph B.slots A.slots)
      (o.G.map Sum.inl ⊔ J.map o.joinMap) (labelSum o B A) where
  onto := by
    rintro (x|x)
    · obtain ⟨a,rfl⟩ := B.branches.onto x
      exact ⟨.inl a,rfl⟩
    · obtain ⟨a,h⟩ := A.branches.onto (.inr x)
      exact ⟨.inr a,congrArg o.joinMap h⟩
  lift := by
    intro x y e
    rcases e with ⟨_,i,j,ij,rfl,rfl⟩ | ⟨_,i,j,ij,rfl,rfl⟩
    · obtain ⟨a,b,ab,rfl,rfl⟩ := B.branches.lift ij
      exact ⟨.inl a,.inl b,ab,rfl,rfl⟩
    · obtain ⟨a,b,ab,rfl,rfl⟩ := A.branches.lift ij
      exact ⟨.inr a,.inr b,ab,rfl,rfl⟩
  connected := by
    intro f hf
    have left := B.branches.connected (f ∘ Sum.inl)
      (fun i j e eq => hf (.inl i) (.inl j) e (congrArg Sum.inl eq))
    have right := A.branches.connected (f ∘ Sum.inr)
      (fun i j e eq => hf (.inr i) (.inr j) e (congrArg o.joinMap eq))
    have cross (x : B.points) (y : A.points)
        (e : Sum.inl (B.label x) = o.joinMap (A.label y)) : f (.inl x) = f (.inr y) := by
      cases h : A.label y with
      | inr a => rw [h] at e; cases e
      | inl a =>
        rw [h] at e
        have hb : B.label x = B.label (B.slots a) :=
          (Sum.inl.inj e).trans (congrFun B.agree a).symm
        have ha : A.label (A.slots a) = A.label y := (congrFun A.agree a).trans h.symm
        refine (left _ _ hb).trans ((hf (.inl (B.slots a)) (.inr (A.slots a))
          ⟨a,rfl,rfl⟩ ?_).trans (right _ _ ha))
        change Sum.inl (B.label (B.slots a)) = o.joinMap (A.label (A.slots a))
        rw [show B.label (B.slots a) = o.b a from congrFun B.agree a,
          show A.label (A.slots a) = Sum.inl a from congrFun A.agree a]
        rfl
    rintro (x|x) (y|y) e
    · exact left _ _ (Sum.inl.inj e)
    · exact cross x y e
    · exact (cross y x e.symm).symm
    · exact right _ _ (Sum.map_injective.mpr ⟨inj, Function.injective_id⟩ e)

include B A in
theorem planarJoin (inj : Function.Injective o.b)
    (closed : ContractionClosed.{max u v}) :
    (o.G.map Sum.inl ⊔ J.map o.joinMap).IsPlanar :=
  (joinBranches o B A inj).planar closed
    ⟨(B.layout.combine A.layout B.slots A.slots B.exposed A.exposed).drawing⟩

end Book.Frame
end FiveMinus
