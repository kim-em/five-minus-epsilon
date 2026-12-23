module

public import FiveMinus.PlaneMapSkeleton

@[expose] public section

/-! Local vertex rotations and faces in a retained map. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained

open Equiv Equiv.Perm
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (S : M.Retained)

private def separateDarts : S.Dart ⊕ {d : D // d ∉ S.darts} ≃ D :=
  Equiv.sumCompl (· ∈ S.darts)

/-- When just the first successor is discarded, move to the second successor. -/
theorem rot_val_of_next_discarded (d : S.Dart) (first : M.rot d.val ∉ S.darts)
    (second : M.rot (M.rot d.val) ∈ S.darts) :
    (S.map.rot d).val = M.rot (M.rot d.val) := by
  let e := S.separateDarts
  let p := e.symm.permCongr M.rot
  let skipped : {d : D // d ∉ S.darts} := ⟨M.rot d.val,first⟩
  let next : S.Dart := ⟨M.rot (M.rot d.val),second⟩
  have h₁ : p (.inl d) = .inr skipped := by
    apply e.injective
    simp only [p, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  have h₂ : p (.inr skipped) = .inl next := by
    apply e.injective
    simp only [p, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  exact congrArg Subtype.val (p.firstReturnInl_apply_of_apply_inr h₁ h₂)

theorem rot_val_of_no_discarded (d : S.Dart)
    (keep : ∀ a, M.tail a = M.tail d.val → a ∈ S.darts) :
    (S.map.rot d).val = M.rot d.val :=
  S.rot_val_of_retained d (keep _ (M.tail_rot _))

theorem rot_val_of_one_discarded (d : S.Dart) (e : D)
    (only : ∀ a, M.tail a = M.tail d.val → (a ∉ S.darts ↔ a = e)) :
    (S.map.rot d).val = if M.rot d.val = e then M.rot e else M.rot d.val := by
  by_cases hd : M.rot d.val = e
  · rw [ite_eq_left hd, ← hd]
    have first := (only _ (M.tail_rot _)).mpr hd
    apply S.rot_val_of_next_discarded d first
    by_contra second
    have e₁ := (only _ ((M.tail_rot _).trans (M.tail_rot _))).mp second
    have eq : M.rot d.val = d.val := M.rot.injective (e₁.trans hd.symm)
    exact first (eq.symm ▸ d.property)
  · rw [ite_eq_right hd]
    apply S.rot_val_of_retained d
    by_contra hm
    exact hd ((only _ (M.tail_rot _)).mp hm)

theorem rot_symm_val_of_retained (d : S.Dart) (prev : M.rot.symm d.val ∈ S.darts) :
    (S.map.rot.symm d).val = M.rot.symm d.val := by
  let e : S.Dart := ⟨M.rot.symm d.val,prev⟩
  have keep : M.rot e.val ∈ S.darts := (M.rot.apply_symm_apply d.val).symm ▸ d.property
  have next : S.map.rot e = d :=
    Subtype.ext ((S.rot_val_of_retained e keep).trans (M.rot.apply_symm_apply _))
  exact congrArg Subtype.val (S.map.rot.symm_apply_eq.mpr next.symm)

theorem rot_symm_val_of_no_discarded (d : S.Dart)
    (keep : ∀ a, M.tail a = M.tail d.val → a ∈ S.darts) :
    (S.map.rot.symm d).val = M.rot.symm d.val :=
  S.rot_symm_val_of_retained d (keep _ (by
    simpa only [Equiv.apply_symm_apply] using (M.tail_rot (M.rot.symm d.val)).symm))

theorem rot_symm_val_of_one_discarded (d : S.Dart) (e : D)
    (only : ∀ a, M.tail a = M.tail d.val → (a ∉ S.darts ↔ a = e)) :
    (S.map.rot.symm d).val = if M.rot.symm d.val = e then M.rot.symm e else M.rot.symm d.val := by
  have tailPrev (a : D) : M.tail (M.rot.symm a) = M.tail a := by
    simpa only [Equiv.apply_symm_apply] using (M.tail_rot (M.rot.symm a)).symm
  by_cases hd : M.rot.symm d.val = e
  · rw [ite_eq_left hd]
    have first := (only _ (tailPrev _)).mpr hd
    have tailE : M.tail e = M.tail d.val := hd ▸ tailPrev d.val
    have keep : M.rot.symm e ∈ S.darts := by
      by_contra he
      have hh := (only _ ((tailPrev _).trans tailE)).mp he
      have eq : e = d.val := M.rot.symm.injective (hh.trans hd.symm)
      exact first ((hd.trans eq).symm ▸ d.property)
    let x : S.Dart := ⟨M.rot.symm e,keep⟩
    have next : S.map.rot x = d := by
      apply Subtype.ext
      have hr : M.rot x.val = e := M.rot.apply_symm_apply e
      have second : M.rot (M.rot x.val) = d.val := by
        rw [hr, ← hd, Equiv.apply_symm_apply]
      exact (S.rot_val_of_next_discarded x ((hr.trans hd.symm).symm ▸ first)
        (second.symm ▸ d.property)).trans second
    exact congrArg Subtype.val (S.map.rot.symm_apply_eq.mpr next.symm)
  · rw [ite_eq_right hd]
    apply S.rot_symm_val_of_retained d
    by_contra hm
    exact hd ((only _ (tailPrev _)).mp hm)

private def dartsAt (v : S.map.Vertex) :
    {d : S.Dart // S.map.tail d = v} ≃
    {d : {d : D // M.tail d = S.vertexEmbedding v} // d.val ∈ S.darts} where
  toFun d := ⟨⟨d.val.val, congrArg S.vertexEmbedding d.property⟩,d.val.property⟩
  invFun d := ⟨⟨d.val.val,d.property⟩,S.vertexEmbedding.injective d.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The darts at a vertex split into the retained and discarded spokes. -/
theorem card_retainedDarts_add_discarded (v : S.map.Vertex) :
    Fintype.card {d : S.Dart // S.map.tail d = v} +
      Fintype.card {d : {d : D // M.tail d = S.vertexEmbedding v} // d.val ∉ S.darts} =
    Fintype.card {d : D // M.tail d = S.vertexEmbedding v} := by
  let e := (S.dartsAt v).sumCongr (Equiv.refl _) |>.trans
    (Equiv.sumCompl (fun d : {d : D // M.tail d = S.vertexEmbedding v} => d.val ∈ S.darts))
  have h := Fintype.card_congr e
  rwa [Fintype.card_sum] at h

end FiveMinus.PlaneMap.RotationSystem.Retained
