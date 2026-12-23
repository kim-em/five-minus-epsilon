module

public import FiveMinus.InteriorNames
public import FiveMinus.RetentionSpokes

@[expose] public section

/-! The missing spokes at an interior vertex are its edges to the rim. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open Equiv Finset
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem missing_iff_rim {i : Fin P.order} {d : D}
    (ht : M.tail d = P.number (.inr i)) : d ∉ P.core.darts ↔ M.head d ∈ P.rim := by
  change ¬ (M.tail d ∉ P.rim ∧ M.head d ∉ P.rim) ↔ _
  rw [ht]
  simp [P.number_off i]

theorem headPin (d : D) (h : M.head d ∈ P.rim) :
    ∃ j : Fin P.rimLength, P.number (.inl j) = M.head d := by
  rcases P.number.surjective (M.head d) with ⟨j, hj⟩
  cases j with
  | inl j => exact ⟨j,hj⟩
  | inr i => exact (P.number_off i (hj.symm ▸ h)).elim

/-- Every pinned neighbour determines exactly one discarded outgoing dart. -/
def pinnedDarts (hs : M.SimpleEdges) (i : Fin P.order) :
    ↥(P.pins i) ≃ {d : D // M.tail d = P.number (.inr i) ∧ d ∉ P.core.darts} := by
  have witness (j : ↥(P.pins i)) : ∃ d, M.tail d = P.number (.inr i) ∧
      M.head d = P.number (.inl j.val) := P.graph_adj ((P.mem_pins _ _).mp j.property)
  let d (j : ↥(P.pins i)) : D := (witness j).choose
  have tail (j : ↥(P.pins i)) : M.tail (d j) = P.number (.inr i) := (witness j).choose_spec.1
  have head (j : ↥(P.pins i)) : M.head (d j) = P.number (.inl j.val) := (witness j).choose_spec.2
  let f (j : ↥(P.pins i)) : {d : D // M.tail d = P.number (.inr i) ∧ d ∉ P.core.darts} :=
    ⟨d j, tail j, (P.missing_iff_rim (tail j)).mpr ((head j).symm ▸ P.boundary_mem j.val)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k e
    have eq : M.head (d j) = M.head (d k) := congrArg (fun x => M.head x.val) e
    exact Subtype.ext (Sum.inl_injective (P.number.injective ((head j).symm.trans (eq.trans (head k)))))
  · intro x
    obtain ⟨j,hj⟩ := P.headPin x.val ((P.missing_iff_rim x.property.1).mp x.property.2)
    have hadj : P.graph.Adj (.inr i) (.inl j) :=
      ⟨fun h => hs.noLoop x.val (x.property.1.trans (h.trans hj)), x.val, x.property.1, hj.symm⟩
    let p : ↥(P.pins i) := ⟨j,(P.mem_pins _ _).mpr hadj⟩
    exact ⟨p,Subtype.ext (hs.unique ((tail p).trans x.property.1.symm) ((head p).trans hj))⟩

/-- The original spokes split into the interior neighbours and the pins. -/
theorem original_spoke_count (hs : M.SimpleEdges) (i : Fin P.order) :
    Fintype.card {a : D // M.tail a = P.number (.inr i)} =
      (P.neighbors i).card + (P.pins i).card := by
  let A := {a : D // M.tail a = P.number (.inr i)}
  let kept : {a : A // a.val ∈ P.core.darts} ≃
      {d : P.core.Dart // P.coreIndex (P.core.map.tail d) = i} :=
    ⟨fun a => ⟨⟨a.val.val,a.property⟩, Sum.inr.inj (P.number.injective
      ((P.coreIndex_tail ⟨a.val.val,a.property⟩).trans a.val.property))⟩,
      fun d => ⟨⟨d.val.val, (P.coreIndex_tail d.val).symm.trans
        (congrArg (fun j => P.number (.inr j)) d.property)⟩,d.val.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let lost : {a : A // a.val ∉ P.core.darts} ≃
      {d : D // M.tail d = P.number (.inr i) ∧ d ∉ P.core.darts} :=
    ⟨fun a => ⟨a.val.val,a.val.property,a.property⟩,
      fun d => ⟨⟨d.val,d.property.1⟩,d.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e : A ≃ ↥(P.neighbors i) ⊕ ↥(P.pins i) :=
    (Equiv.sumCompl (fun a : A => a.val ∈ P.core.darts)).symm.trans
      ((kept.trans (P.atVertex hs i)).sumCongr (lost.trans (P.pinnedDarts hs i).symm))
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr e

theorem core_spoke_mem_of_no_pins (hs : M.SimpleEdges) {i : Fin P.order}
    (h : (P.pins i).card = 0) {d : D} (ht : M.tail d = P.number (.inr i)) :
    d ∈ P.core.darts := by
  by_contra hd
  let j := (P.pinnedDarts hs i).symm ⟨d,ht,hd⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨j.val,j.property⟩)) h

theorem core_spoke_missing_iff_of_one_pin (hs : M.SimpleEdges) {i : Fin P.order}
    (h : (P.pins i).card = 1) (j : ↥(P.pins i)) {d : D} (ht : M.tail d = P.number (.inr i)) :
    d ∉ P.core.darts ↔ d = (P.pinnedDarts hs i j).val := by
  constructor
  · intro hd
    let z : {d : D // M.tail d = P.number (.inr i) ∧ d ∉ P.core.darts} := ⟨d,ht,hd⟩
    obtain ⟨a,ha⟩ := card_eq_one.mp h
    have eq (p : ↥(P.pins i)) : p.val = a := by simpa [ha] using p.property
    have he : (P.pinnedDarts hs i).symm z = j := Subtype.ext ((eq _).trans (eq j).symm)
    exact congrArg Subtype.val (((P.pinnedDarts hs i).apply_symm_apply z).symm.trans
      (congrArg (P.pinnedDarts hs i) he))
  · rintro rfl
    exact (P.pinnedDarts hs i j).property.2

theorem core_rot_no_pins (hs : M.SimpleEdges) {i : Fin P.order}
    (h : (P.pins i).card = 0) (d : P.core.Dart) (ht : M.tail d.val = P.number (.inr i)) :
    (P.core.map.rot d).val = M.rot d.val :=
  P.core.rot_val_of_no_discarded d (fun _ htail => P.core_spoke_mem_of_no_pins hs h (htail.trans ht))

theorem core_rot_symm_no_pins (hs : M.SimpleEdges) {i : Fin P.order}
    (h : (P.pins i).card = 0) (d : P.core.Dart) (ht : M.tail d.val = P.number (.inr i)) :
    (P.core.map.rot.symm d).val = M.rot.symm d.val :=
  P.core.rot_symm_val_of_no_discarded d (fun _ htail => P.core_spoke_mem_of_no_pins hs h (htail.trans ht))

theorem core_rot_one_pin (hs : M.SimpleEdges) {i : Fin P.order}
    (h : (P.pins i).card = 1) (j : ↥(P.pins i)) (d : P.core.Dart)
    (ht : M.tail d.val = P.number (.inr i)) :
    let e := (P.pinnedDarts hs i j).val
    (P.core.map.rot d).val = if M.rot d.val = e then M.rot e else M.rot d.val :=
  P.core.rot_val_of_one_discarded d _ (fun _ htail =>
    P.core_spoke_missing_iff_of_one_pin hs h j (htail.trans ht))

theorem core_rot_symm_one_pin (hs : M.SimpleEdges) {i : Fin P.order}
    (h : (P.pins i).card = 1) (j : ↥(P.pins i)) (d : P.core.Dart)
    (ht : M.tail d.val = P.number (.inr i)) :
    let e := (P.pinnedDarts hs i j).val
    (P.core.map.rot.symm d).val = if M.rot.symm d.val = e then M.rot.symm e else M.rot.symm d.val :=
  P.core.rot_symm_val_of_one_discarded d _ (fun _ htail =>
    P.core_spoke_missing_iff_of_one_pin hs h j (htail.trans ht))

end FiveMinus.PlaneMap.RotationSystem.Disc
