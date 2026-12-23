module

public import FiveMinus.ChargesMap
public import FiveMinus.InteriorCountsShort

@[expose] public section

/-! Facts about the intact and outer sectors used to lift an interior
five's cyclic link back to the host disc. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained

open Equiv Equiv.Perm Finset
open FiveMinus.Discharge.MapNeighbors
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (S : M.Retained)

theorem intact_of_not_outer (a : S.Dart) (ha : S.map.face a ∉ S.outer) :
    M.face a.val ∈ S.intact := by
  have step (n : ℕ) : ((S.map.facePerm ^ n) a).val = (M.facePerm ^ n) a.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let b := (S.map.facePerm ^ n) a
      have hface : S.map.face b = S.map.face a :=
        S.map.face_eq_iff.mpr (show S.map.facePerm.SameCycle b a from
          (show S.map.facePerm.SameCycle a b from ⟨n, by rw [zpow_natCast]⟩).symm)
      have hk : M.facePerm b.val ∈ S.darts := by
        by_contra h
        exact
        ha ((S.mem_outer _).mpr ⟨b, hface, h⟩)
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        S.facePerm_val_of_retained _ hk, ih]
  apply (S.mem_intact _).mpr
  intro d hd
  obtain ⟨n, _, _, hn⟩ := (M.face_eq_iff.mp hd.symm).exists_pow_eq M.facePerm
  exact (hn ▸ step n) ▸ ((S.map.facePerm ^ n) a).property

theorem outer_face_unique (conn : M.Connected) (lost : ∃ d, d ∉ S.darts)
    (count : S.outer.card = Fintype.card S.map.Component)
    (a b : S.Dart) (ha : S.map.face a ∈ S.outer) (hb : S.map.face b ∈ S.outer)
    (same : S.map.component a = S.map.component b) : S.map.face a = S.map.face b := by
  let root (f : ↥S.outer) := (S.map.face_surjective f.val).choose
  let q (f : ↥S.outer) := S.map.component (root f)
  have agree (f : ↥S.outer) (d : S.Dart) (hf : S.map.face d = f.val) :
      q f = S.map.component d := S.map.same_component_of_sameFace
    (S.map.face_eq_iff.mp ((S.map.face_surjective f.val).choose_spec.trans hf.symm))
  have onto : Function.Surjective q := by
    intro c
    obtain ⟨a, ha, h⟩ := S.outer_exists conn lost c
    have houter : S.map.face a ∈ S.outer := (S.mem_outer _).mpr ⟨a, rfl, h⟩
    exact ⟨⟨S.map.face a, houter⟩, (agree _ a rfl).trans ha⟩
  have eq : Fintype.card ↥S.outer = Fintype.card S.map.Component := (Fintype.card_coe _).trans count
  have inj := ((Fintype.bijective_iff_surjective_and_card q).mpr ⟨onto, eq⟩).injective
  exact congrArg Subtype.val (inj ((agree ⟨_, ha⟩ a rfl).trans (same.trans (agree ⟨_, hb⟩ b rfl).symm)))

end FiveMinus.PlaneMap.RotationSystem.Retained

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm Finset
open FiveMinus.Discharge.MapNeighbors
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D}

theorem triangle_simpleFace (hs : M.SimpleEdges) {f : M.Face} (tri : M.perimeter f = 3) :
    M.SimpleFace f := by
  intro a b ha hb ht
  let darts := (univ : Finset D).filter (fun d => M.face d = f)
  have cyc : M.facePerm.IsCycleOn (darts : Set D) := by
    refine ⟨M.facePerm.bijOn (by intro d; simp [darts]), ?_⟩
    intro d hd e he
    exact M.face_eq_iff.mp ((Finset.mem_filter.mp hd).2.trans (Finset.mem_filter.mp he).2.symm)
  have card : darts.card = 3 := by
    unfold darts
    rw [← Fintype.card_subtype]
    exact tri
  obtain ⟨i, hi, he⟩ := cyc.exists_pow_eq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  rw [card] at hi
  interval_cases i
  · simpa using he
  · have h : M.facePerm a = b := by simpa using he
    exact (hs.noLoop a (ht.trans ((congrArg M.tail h).symm.trans (M.tail_facePerm _)))).elim
  · have h : M.facePerm (M.facePerm a) = b := by simpa [pow_succ', Equiv.Perm.mul_apply] using he
    have hb' : M.facePerm b = a := (congrArg M.facePerm h).symm.trans
      (FaceCycles.triangle_return M a (ha.symm ▸ tri))
    exact (hs.noLoop b (ht.symm.trans ((congrArg M.tail hb').symm.trans (M.tail_facePerm _)))).elim

end FiveMinus.PlaneMap.RotationSystem
