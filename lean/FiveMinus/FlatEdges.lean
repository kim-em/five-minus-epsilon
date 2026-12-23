module

public import FiveMinus.FlatExterior

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure
open SimpleGraph Certificate Finset
open scoped Classical
universe u

theorem patch_iff (z : Sym2 (Fin 14 ⊕ Fin 10)) :
    z ∈ patchInsertion.neqs ↔
    (∃ i j, (i,j) ∈ patchEdges ∧ s(Sum.inr i,Sum.inr j) = z) ∨
    (∃ i : Fin 10, ∃ j ∈ decodeSpokes patchContacts[i.val]!, s(Sum.inr i,Sum.inl j) = z) := by
  simp only [patchInsertion,mem_union,List.mem_toFinset,List.mem_map,Prod.exists,mem_biUnion,
    mem_univ, true_and,mem_image]

variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
  {S : FlatSite P} (X : S.Exposure) (B : Chart P k m) (hs : M.SimpleEdges)

def patchName : Fin 14 ⊕ Fin 10 → Fin k ⊕ Fin m :=
  Sum.elim (S.toOld B ∘ X.inner B) (fun i => .inr (S.number B (.inr i)))

theorem decode_inner (j : Fin 14) :
    B.num (X.patchName B (.inl j)) = M.tail (X.r j.rev).val.val :=
  S.decode_label B _

theorem inner_away (j : Fin 14) : B.num (X.patchName B (.inl j)) ∉ Set.range S.core :=
  S.avoids B (X.inner B j)

theorem patch_mem {z} (h : z ∈ patchInsertion.neqs) :
    z.map (X.patchName B) ∈ B.graph.edgeFinset := by
  rcases (patch_iff z).mp h with ⟨i,j,hh,rfl⟩|⟨i,j,hh,rfl⟩
  · apply mem_edgeFinset.mpr
    change M.underlyingGraph.Adj (B.num (.inr (S.number B (.inr i))))
      (B.num (.inr (S.number B (.inr j))))
    rw [S.number_core,S.number_core]
    exact (X.internal i j).mpr (.inl hh)
  · apply mem_edgeFinset.mpr
    change M.underlyingGraph.Adj (B.num (.inr (S.number B (.inr i))))
      (B.num (X.patchName B (.inl j)))
    rw [S.number_core]
    exact (X.external i _ (X.inner_away B j)).mpr ⟨j,hh,(X.decode_inner B j).symm⟩

theorem internal_mem {i j} (h : M.underlyingGraph.Adj (S.core i) (S.core j)) :
    s(X.patchName B (.inr i),X.patchName B (.inr j)) ∈ pairs (X.patchName B) patchInsertion.neqs := by
  rcases (X.internal i j).mp h with e|e
  · exact (mem_pairs _ _ _).mpr ⟨_,(patch_iff _).mpr (.inl ⟨i,j,e,rfl⟩),rfl⟩
  · rw [Sym2.eq_swap]
    exact (mem_pairs _ _ _).mpr ⟨_,(patch_iff _).mpr (.inl ⟨j,i,e,rfl⟩),rfl⟩

theorem external_mem {i x} (h : M.underlyingGraph.Adj (S.core i) (S.decode B x)) :
    s(X.patchName B (.inr i),S.toOld B x) ∈ pairs (X.patchName B) patchInsertion.neqs := by
  obtain ⟨j,hj,eq⟩ := (X.external i _ (S.avoids B x)).mp h
  have he : X.patchName B (.inl j) = S.toOld B x :=
    B.num.injective ((X.decode_inner B j).trans eq)
  rw [← he]
  exact (mem_pairs _ _ _).mpr ⟨_,(patch_iff _).mpr (.inr ⟨i,j,hj,rfl⟩),rfl⟩

theorem partition_names (x : Fin k ⊕ Fin m) :
    (∃ t, S.toOld B t = x) ∨ (∃ i, X.patchName B (.inr i) = x) := by
  cases x with
  | inl t => exact .inl ⟨.inl t,rfl⟩
  | inr t =>
    obtain ⟨i|i,rfl⟩ := (S.number B).surjective t
    · exact .inl ⟨.inr i,rfl⟩
    · exact .inr ⟨i,rfl⟩

theorem cover_edge {x y} (e : B.graph.Adj x y) :
    s(x,y) ∈ pairs (S.toOld B) (S.piece B).edges ∨
    s(x,y) ∈ pairs (X.patchName B) patchInsertion.neqs := by
  rcases X.partition_names B x with ⟨a,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases X.partition_names B y with ⟨b,rfl⟩ | ⟨j,rfl⟩
  · exact .inl ((mem_pairs _ _ _).mpr ⟨s(a,b),mem_edgeFinset.mpr
      (show (S.keptGraph B).Adj a b from e),rfl⟩)
  · right
    rw [Sym2.eq_swap]
    apply X.external_mem B
    rw [← S.number_core B j]
    exact e.symm
  · right
    apply X.external_mem B
    rw [← S.number_core B i]
    exact e
  · right
    apply X.internal_mem B
    rw [← S.number_core B i,← S.number_core B j]
    exact e

theorem assembled :
    pairs (Sum.map id (S.number B)) ((X.exterior B hs).composeInsertion patchInsertion).neqs =
      B.graph.edgeFinset := by
  let E := X.exterior B hs
  let f := Sum.map (id : Fin k → Fin k) (S.number B)
  let a := Equiv.sumAssoc (Fin k) (Fin (S.count B)) (Fin 10)
  have old (z : Sym2 (Fin k ⊕ Fin (S.count B))) :
      ((z.map Sum.inl).map a).map f = z.map (S.toOld B) := by
    rw [Sym2.map_map,Sym2.map_map]
    congr 1
    funext x
    cases x <;> rfl
  have new (z : Sym2 (Fin 14 ⊕ Fin 10)) :
      ((z.map E.joinMap).map a).map f = z.map (X.patchName B) := by
    rw [Sym2.map_map,Sym2.map_map]
    congr 1
    funext x
    cases x with
    | inr => rfl
    | inl i =>
      change f (a (.inl (X.inner B i))) = S.toOld B (X.inner B i)
      cases X.inner B i <;> rfl
  ext z
  simp only [RimExterior.composeInsertion,RimExterior.compose,mem_pairs,mem_union]
  constructor
  · rintro ⟨_,⟨_,(⟨t,ht,rfl⟩|⟨t,ht,rfl⟩),rfl⟩,rfl⟩
    · rw [old]
      exact (S.piece B).sub ((mem_pairs _ _ _).mpr ⟨t,ht,rfl⟩)
    · rw [new]
      exact X.patch_mem B ht
  · induction z using Sym2.ind with
    | mk x y =>
      intro h
      rcases X.cover_edge B (mem_edgeFinset.mp h) with h|h
      · obtain ⟨t,ht,eq⟩ := (mem_pairs _ _ _).mp h
        exact ⟨_,⟨_,.inl ⟨t,ht,rfl⟩,rfl⟩,(old t).trans eq⟩
      · obtain ⟨t,ht,eq⟩ := (mem_pairs _ _ _).mp h
        exact ⟨_,⟨_,.inr ⟨t,ht,rfl⟩,rfl⟩,(new t).trans eq⟩
end FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure
