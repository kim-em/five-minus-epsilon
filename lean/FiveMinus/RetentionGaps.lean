module

public import FiveMinus.RetentionDisc

@[expose] public section

/-! An outer corner of the interior map is precisely a corner that skips
one or more darts of the triangulated disc. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm Finset
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D}

namespace Retained

theorem outer_of_missing_predecessor (S : M.Retained) (a : S.Dart)
    (h : M.rot.symm a.val ∉ S.darts) : S.map.face a ∈ S.outer := by
  let d := S.map.rot.symm a
  let b := S.map.rev d
  have step : S.map.facePerm b = a := by
    change S.map.rot (S.map.rev (S.map.rev d)) = a
    rw [S.map.rev_invol, show S.map.rot d = a from S.map.rot.apply_symm_apply _]
  refine (S.mem_outer _).mpr ⟨b, (S.map.face_facePerm b).symm.trans (congrArg S.map.face step), ?_⟩
  intro kept
  have hstep := (congrArg Subtype.val step).symm.trans (S.facePerm_val_of_retained b kept)
  change a.val = M.rot (M.rev (M.rev d.val)) at hstep
  rw [M.rev_invol] at hstep
  exact h ((congrArg M.rot.symm hstep).symm ▸ (M.rot.symm_apply_apply d.val).symm ▸ d.property)

end Retained

namespace Disc

variable (P : M.Disc)

private theorem triangle_steps {d : D} (h : M.perimeter (M.face d) = 3) :
    M.facePerm (M.facePerm (M.facePerm d)) = d ∧
      ∀ x, M.face x = M.face d → ∃ n : Fin 3, (M.facePerm ^ n.val) d = x := by
  let F := (univ : Finset D).filter fun a => M.face a = M.face d
  have mf (a : D) : a ∈ F ↔ M.face a = M.face d := by simp [F]
  have cyc : M.facePerm.IsCycleOn (F : Set D) := by
    refine ⟨M.facePerm.bijOn (fun a => ?_), ?_⟩
    · change M.facePerm a ∈ F ↔ a ∈ F
      simp only [mf, M.face_facePerm]
    · intro a ha b hb
      exact M.face_eq_iff.mp (((mf a).mp ha).trans ((mf b).mp hb).symm)
  have card : F.card = 3 := by
    rw [← Fintype.card_subtype (fun a => M.face a = M.face d)]
    exact h
  have da : d ∈ F := (mf d).mpr rfl
  have go := cyc.pow_card_apply da
  rw [card] at go
  constructor
  · simpa only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply] using go
  · intro x hx
    obtain ⟨n, hn, eq⟩ := cyc.exists_pow_eq da ((mf x).mpr hx)
    rw [card] at hn
    exact ⟨⟨n,hn⟩,eq⟩

theorem core_intact_of_predecessor (tri : P.Triangulated) (a : P.core.Dart)
    (prev : M.rot.symm a.val ∈ P.core.darts) : M.face a.val ∈ P.core.intact := by
  have h : M.face a.val ∈ P.innerFaces :=
    mem_erase.mpr ⟨fun e => a.property.1 (P.tail_rim e),mem_univ _⟩
  obtain ⟨turn, every⟩ := triangle_steps (M := M) (tri _ h)
  have third : M.facePerm (M.facePerm a.val) = M.rev (M.rot.symm a.val) := by
    apply M.facePerm.injective
    rw [turn]
    change a.val = M.rot (M.rev (M.rev (M.rot.symm a.val)))
    rw [M.rev_invol, Equiv.apply_symm_apply]
  have keptThird : M.facePerm (M.facePerm a.val) ∈ P.core.darts :=
    third.symm ▸ (P.core.rev_mem _).mpr prev
  have keptSecond : M.facePerm a.val ∈ P.core.darts :=
    ⟨(M.tail_facePerm _).symm ▸ a.property.2,
      M.tail_facePerm (M.facePerm a.val) ▸ keptThird.1⟩
  apply (P.core.mem_intact _).mpr
  intro x hx
  obtain ⟨i,rfl⟩ := every x hx
  fin_cases i
  · exact a.property
  · exact keptSecond
  · exact keptThird

theorem core_outer_iff_missing_predecessor (tri : P.Triangulated) (a : P.core.Dart) :
    P.core.map.face a ∈ P.core.outer ↔ M.rot.symm a.val ∉ P.core.darts := by
  constructor
  · intro h prev
    exact P.core.not_outer a (P.core_intact_of_predecessor tri a prev) h
  · exact P.core.outer_of_missing_predecessor a

theorem core_no_outer_of_no_pins (tri : P.Triangulated) (hs : M.SimpleEdges)
    {i : Fin P.order} (pin : (P.pins i).card = 0)
    (a : P.core.Dart) (ht : P.coreIndex (P.core.map.tail a) = i) :
    P.core.map.face a ∉ P.core.outer := by
  have tail : M.tail (M.rot.symm a.val) = P.number (.inr i) := by
    have e := M.tail_rot (M.rot.symm a.val)
    rw [M.rot.apply_symm_apply] at e
    rw [← e, ← P.coreIndex_tail a, ht]
  exact fun h => (P.core_outer_iff_missing_predecessor tri a).mp h
    (P.core_spoke_mem_of_no_pins hs pin tail)

theorem core_unique_outer_of_one_pin (tri : P.Triangulated) (hs : M.SimpleEdges)
    {i : Fin P.order} (pin : (P.pins i).card = 1)
    (a b : P.core.Dart) (ha : P.coreIndex (P.core.map.tail a) = i)
    (hb : P.coreIndex (P.core.map.tail b) = i)
    (oa : P.core.map.face a ∈ P.core.outer) (ob : P.core.map.face b ∈ P.core.outer) : a = b := by
  have existsPin : 0 < (P.pins i).card := by rw [pin]; decide
  obtain ⟨j,hj⟩ := card_pos.mp existsPin
  let p : ↥(P.pins i) := ⟨j,hj⟩
  have tail (x : P.core.Dart) (hx : P.coreIndex (P.core.map.tail x) = i) :
      M.tail (M.rot.symm x.val) = P.number (.inr i) := by
    have e := M.tail_rot (M.rot.symm x.val)
    rw [M.rot.apply_symm_apply] at e
    rw [← e, ← P.coreIndex_tail x, hx]
  have ea := (P.core_spoke_missing_iff_of_one_pin hs pin p (tail a ha)).mp
    ((P.core_outer_iff_missing_predecessor tri a).mp oa)
  have eb := (P.core_spoke_missing_iff_of_one_pin hs pin p (tail b hb)).mp
    ((P.core_outer_iff_missing_predecessor tri b).mp ob)
  exact Subtype.ext (M.rot.symm.injective (ea.trans eb.symm))

end Disc

end FiveMinus.PlaneMap.RotationSystem
