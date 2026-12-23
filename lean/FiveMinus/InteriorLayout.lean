module

public import FiveMinus.InteriorDual

@[expose] public section

/-! A walk not touching a deletion is an original face, with the same
darts, perimeter and simplicity. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained
open Equiv Equiv.Perm Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (S : M.Retained)

def intactDarts (f : ↥S.intact) :
    {a : S.Dart // S.map.face a = S.intactFace f} ≃ {d : D // M.face d = f.val} where
  toFun a := ⟨a.val.val,((S.intactFace_iff f _).mp a.property.symm).symm⟩
  invFun d := ⟨⟨d.val,(S.mem_intact _).mp f.property _ d.property⟩,
    ((S.intactFace_iff f _).mpr d.property.symm).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem intact_perimeter (f : ↥S.intact) :
    S.map.perimeter (S.intactFace f) = M.perimeter f.val :=
  Fintype.card_congr (S.intactDarts f)

theorem intact_simple (f : ↥S.intact) (hs : M.SimpleFace f.val) :
    S.map.SimpleFace (S.intactFace f) := by
  intro x y hx hy e
  exact Subtype.ext (hs ((S.intactFace_iff _ _).mp hx.symm).symm
    ((S.intactFace_iff _ _).mp hy.symm).symm ((S.tail_eq_iff _ _).mp e))

theorem classify_face (counts : S.intact.card + S.outer.card = S.map.faceCount)
    {f : S.map.Face} (hf : f ∉ S.outer) : ∃ g, S.intactFace g = f := by
  have hd : Disjoint (univ.map S.intactFace) S.outer := by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨g,_,rfl⟩ := mem_map.mp hx
    exact S.intactFace_not_outer g
  have h : univ.map S.intactFace ∪ S.outer = univ := by
    apply eq_univ_of_card
    rwa [card_union_of_disjoint hd,card_map,card_univ,Fintype.card_coe,← S.map.faceCount_eq]
  obtain ⟨g,_,e⟩ := mem_map.mp ((mem_union.mp
    (show f ∈ univ.map S.intactFace ∪ S.outer by rw [h]; exact mem_univ f)).resolve_right hf)
  exact ⟨g,e⟩

theorem visit_of_missing (a : S.Dart) {d : D} (hd : d ∉ S.darts)
    (tail : M.tail a.val = M.tail d) :
    ∃ e : S.Dart, S.map.tail e = S.map.tail a ∧ S.map.face e ∈ S.outer := by
  by_contra! none
  have next (x : S.Dart) (hx : M.tail x.val = M.tail a.val) : M.rot x.val ∈ S.darts := by
    let z := S.map.rev x
    have he : S.map.tail (S.map.facePerm z) = S.map.tail a := by
      rw [S.map.tail_facePerm,head]
      exact (S.tail_eq_iff _ _).mpr ((congrArg M.tail (M.rev_invol x.val)).trans hx)
    by_contra h
    apply none _ he
    refine (S.mem_outer _).mpr ⟨z,(S.map.face_facePerm z).symm,?_⟩
    change M.rot (M.rev (M.rev x.val)) ∉ S.darts
    rwa [M.rev_invol]
  have all (i : ℕ) : (M.rot ^ i) a.val ∈ S.darts ∧ M.tail ((M.rot ^ i) a.val) = M.tail a.val := by
    induction i with
    | zero => exact ⟨a.property,rfl⟩
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply]
      exact ⟨next ⟨_,ih.1⟩ ih.2,(M.tail_rot _).trans ih.2⟩
  obtain ⟨n,_,_,e⟩ := (M.tail_eq_iff.mp tail).exists_pow_eq M.rot
  exact hd (e ▸ (all n).1)
end FiveMinus.PlaneMap.RotationSystem.Retained
