module

public import FiveMinus.ChargesCoreSectors
public import FiveMinus.ChargesSpokeNumbering
public import FiveMinus.RetentionGaps

@[expose] public section

/-! Lift the numbered neighbour rotations of deep and single fives to the host disc. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm Finset
open FiveMinus.Discharge FiveMinus.Discharge.MapNeighbors
open scoped Classical

universe u
variable {D : Type u} {M : RotationSystem D}

namespace FiveSpokes

/-- Read the same cyclic star starting at another spoke. -/
def cyclicShift (L : M.FiveSpokes) (i : Fin 5) : M.FiveSpokes where
  spoke := (Equiv.addLeft i).toEmbedding.trans L.spoke
  next j := by
    change M.rot (L.spoke (i + j)) = L.spoke (i + (j + 1))
    rw [L.next, add_assoc]
  distinctHeads := L.distinctHeads.comp (Equiv.addLeft i).injective
  central j := (L.central (i + j)).trans (L.central (i + 0)).symm
  noLoop j h := L.noLoop (i + j) (h.trans (L.central (i + 0)))

@[simp] theorem cyclicShift_spoke (L : M.FiveSpokes) (i j : Fin 5) :
    (L.cyclicShift i).spoke j = L.spoke (i + j) := rfl

@[simp] theorem cyclicShift_center (L : M.FiveSpokes) (i : Fin 5) :
    (L.cyclicShift i).center = L.center := L.central (i + 0)

@[simp] theorem cyclicShift_neighbor (L : M.FiveSpokes) (i j : Fin 5) :
    (L.cyclicShift i).neighbor j = L.neighbor (i + j) := rfl

end FiveSpokes

namespace Disc

variable [Fintype D]
variable (P : M.Disc) (hs : M.SimpleEdges) (noniso : P.NoIsolated) (noFour : P.NoFourFives)

section Deep

variable (w : Fin P.order) (hw : w ∈ P.actualCounts.deepFives)

/-- The original dart of a numbered spoke at a deep five. -/
def deepHostDart (i : Fin 5) : D :=
  ((P.actualIdentification hs noniso).deepDart (P.actualGraph noFour) w hw i).val.val

theorem deepHostDart_tail (i : Fin 5) : M.tail (P.deepHostDart hs noniso noFour w hw i) =
    P.number (.inr w) := by
  let d := (P.actualIdentification hs noniso).deepDart (P.actualGraph noFour) w hw i
  exact (P.coreIndex_tail d.val).symm.trans (congrArg (fun j => P.number (.inr j)) d.property)

theorem deepHostDart_head (i : Fin 5) : M.head (P.deepHostDart hs noniso noFour w hw i) =
    P.number (.inr ((P.actualIdentification hs noniso).link (P.actualGraph noFour) w i)) := by
  rw [(P.actualIdentification hs noniso).link_head (P.actualGraph noFour) w hw i]
  exact (P.coreIndex_head _).symm

theorem deepHostDart_injective :
    Function.Injective (P.deepHostDart hs noniso noFour w hw) := by
  intro i j h
  let J := P.actualIdentification hs noniso
  let G := P.actualGraph noFour
  have h' : J.deepDart G w hw i = J.deepDart G w hw j := Subtype.ext (Subtype.ext h)
  exact (finCongr (Identification.deepCard G hw).symm).injective
    ((J.rotation w).injective ((J.atVertex w).symm.injective h'))

theorem deepHostDart_next (i : Fin 5) :
    M.rot (P.deepHostDart hs noniso noFour w hw i) = P.deepHostDart hs noniso noFour w hw (i + 1) := by
  let d := (P.actualIdentification hs noniso).deepDart (P.actualGraph noFour) w hw i
  have hpin : (P.pins w).card = 0 := (mem_deepFives_iff.mp hw).2
  have e := P.core_rot_no_pins hs hpin d.val (P.deepHostDart_tail hs noniso noFour w hw i)
  exact e.symm.trans (congrArg Subtype.val
    ((P.actualIdentification hs noniso).deepDart_next (P.actualGraph noFour) w hw i))

/-- Start the original degree-five star at the first flank of a complete position. -/
def deepSpokes (i : Fin 5) : M.FiveSpokes :=
  let d := P.deepHostDart hs noniso noFour w hw
  { spoke := ⟨fun j => d (i + (j + 4)), fun j k e =>
      add_right_cancel (add_left_cancel (P.deepHostDart_injective hs noniso noFour w hw e))⟩
    next := fun j => by
      change M.rot (d (i + (j + 4))) = d (i + (j + 1 + 4))
      rw [P.deepHostDart_next]
      congr 1
      ac_rfl
    distinctHeads := fun j k e => by
      apply add_right_cancel (b := (4 : Fin 5))
      apply add_left_cancel (a := i)
      apply P.deepHostDart_injective hs noniso noFour w hw
      exact hs.unique ((P.deepHostDart_tail hs noniso noFour w hw _).trans
        (P.deepHostDart_tail hs noniso noFour w hw _).symm) e
    central := fun j => (P.deepHostDart_tail hs noniso noFour w hw _).trans
      (P.deepHostDart_tail hs noniso noFour w hw _).symm
    noLoop := fun j e => hs.noLoop (d (i + (j + 4)))
      (((P.deepHostDart_tail hs noniso noFour w hw _).trans
        (P.deepHostDart_tail hs noniso noFour w hw _).symm).trans e.symm) }

theorem deepSpokes_center (i : Fin 5) :
    (P.deepSpokes hs noniso noFour w hw i).center = P.number (.inr w) :=
  P.deepHostDart_tail hs noniso noFour w hw _

theorem deepSpokes_degree (i : Fin 5) :
    Fintype.card {d : D // M.tail d = (P.deepSpokes hs noniso noFour w hw i).center} = 5 := by
  rw [P.deepSpokes_center hs noniso noFour w hw i, P.original_spoke_count hs]
  exact (mem_deepFives_iff.mp hw).1

theorem deepSpokes_neighbor (i j : Fin 5) :
    (P.deepSpokes hs noniso noFour w hw i).neighbor j =
      P.number (.inr ((P.actualIdentification hs noniso).link (P.actualGraph noFour) w (i + (j + 4)))) :=
  P.deepHostDart_head hs noniso noFour w hw _

variable (simple : ∀ f, M.SimpleFace f) (len : ∀ f, 3 ≤ M.perimeter f)

theorem deepHostDart_triangle (i : Fin 5)
    (ht : (P.actualLayout hs noniso simple len).sector (P.actualGraph noFour) w i = .triangle) :
    M.perimeter (M.face (P.deepHostDart hs noniso noFour w hw (i + 1))) = 3 := by
  let A := P.actualLayout hs noniso simple len
  let G := P.actualGraph noFour
  let d := ((P.actualIdentification hs noniso).deepDart G w hw (i + 1)).val
  have addr : A.address d = .triangle := (A.sector_eq_address G w hw i).symm.trans ht
  have hout : P.core.map.face d ∉ P.core.outer := by
    intro h
    change P.core.map.face d ∈ A.outer at h
    rw [FaceLayout.address, dite_eq_left h] at addr
    cases addr
  exact (P.core_perimeter_of_intact d (P.core.intact_of_not_outer d hout)).symm.trans
    (A.triangle_of_address d addr)

theorem deepSpokes_triangles (i : Fin 5)
    (complete : ((P.actualLayout hs noniso simple len).sectors (P.actualGraph noFour)).Complete w i) :
    M.perimeter (M.face ((P.deepSpokes hs noniso noFour w hw i).spoke 1)) = 3 ∧
      M.perimeter (M.face ((P.deepSpokes hs noniso noFour w hw i).spoke 2)) = 3 := by
  constructor
  · change M.perimeter (M.face (P.deepHostDart hs noniso noFour w hw (i + (1 + 4)))) = 3
    rw [show (1 + 4 : Fin 5) = 0 by decide, add_zero]
    have e : (i + 4) + 1 = i := by rw [add_assoc, show (4 + 1 : Fin 5) = 0 by decide, add_zero]
    simpa only [e] using P.deepHostDart_triangle hs noniso noFour w hw simple len (i + 4) complete.1
  · change M.perimeter (M.face (P.deepHostDart hs noniso noFour w hw (i + (2 + 4)))) = 3
    exact P.deepHostDart_triangle hs noniso noFour w hw simple len i complete.2

end Deep

section Single

variable (simple : ∀ f, M.SimpleFace f) (len : ∀ f, 3 ≤ M.perimeter f)
variable (o : Fin P.outerVisits) (hw : P.actualCounts.visit o ∈ P.actualCounts.singleFives)

def singleCoreDart (j : Fin 4) : P.core.Dart :=
  ((P.actualLayout hs noniso simple len).singleDarts (P.actualGraph noFour) o hw j).val

theorem singleCoreDart_tail (j : Fin 4) :
    M.tail (P.singleCoreDart hs noniso noFour simple len o hw j).val =
      P.number (.inr (P.actualCounts.visit o)) := by
  let d := (P.actualLayout hs noniso simple len).singleDarts (P.actualGraph noFour) o hw j
  exact (P.coreIndex_tail d.val).symm.trans (congrArg (fun j => P.number (.inr j)) d.property)

private theorem singleCoreDart_outer_zero :
    P.core.map.face (P.singleCoreDart hs noniso noFour simple len o hw 0) ∈ P.core.outer := by
  unfold singleCoreDart
  rw [FaceLayout.singleDarts_zero]
  exact (P.outerNumber o).property

private theorem singleCoreDart_no_outer
    (tri : ∀ j : Fin 4, j ≠ 0 → P.core.map.perimeter
      (P.core.map.face (P.singleCoreDart hs noniso noFour simple len o hw j)) = 3)
    (j : Fin 4) (hj : j ≠ 0) :
    P.core.map.face (P.singleCoreDart hs noniso noFour simple len o hw j) ∉ P.core.outer := by
  let d := P.singleCoreDart hs noniso noFour simple len o hw
  intro hout
  have ht : P.core.map.tail (d j) = P.core.map.tail (d 0) :=
    (P.core.tail_eq_iff _ _).mpr ((P.singleCoreDart_tail hs noniso noFour simple len o hw j).trans
      (P.singleCoreDart_tail hs noniso noFour simple len o hw 0).symm)
  have hf := P.core.outer_face_unique P.sphere.1 P.lost P.core_counts.2.1 (d j) (d 0) hout
    (P.singleCoreDart_outer_zero hs noniso noFour simple len o hw)
    (P.core.map.same_component_of_sameVertex ht)
  have eq := RotationSystem.triangle_simpleFace (P.core.simpleEdges hs) (tri j hj) rfl hf.symm ht
  exact hj (((P.actualLayout hs noniso simple len).singleDarts (P.actualGraph noFour) o hw).injective
    (Subtype.ext eq))

include hw in
def singlePinName : ↥(P.pins (P.actualCounts.visit o)) := by
  have one : (P.pins (P.actualCounts.visit o)).card = 1 := (mem_singleFives_iff.mp hw).2
  have somePin := card_pos.mp (show 0 < (P.pins (P.actualCounts.visit o)).card from one.symm ▸ one_pos)
  exact ⟨somePin.choose,somePin.choose_spec⟩

include hw in
/-- The single discarded spoke at an interior five with one rim neighbour. -/
def singlePinDart : D :=
  (P.pinnedDarts hs _ (P.singlePinName o hw)).val

private theorem singlePin_tail :
    M.tail (P.singlePinDart hs o hw) = P.number (.inr (P.actualCounts.visit o)) :=
  (P.pinnedDarts hs _ (P.singlePinName o hw)).property.1

private theorem singlePin_missing : P.singlePinDart hs o hw ∉ P.core.darts :=
  (P.pinnedDarts hs _ (P.singlePinName o hw)).property.2

theorem singlePin_head_rim : M.head (P.singlePinDart hs o hw) ∈ P.rim := by
  by_contra h
  exact P.singlePin_missing hs o hw
    ⟨(P.singlePin_tail hs o hw).symm ▸ P.number_off _,h⟩

private theorem singlePin_next
    (tri : ∀ j : Fin 4, j ≠ 0 → P.core.map.perimeter
      (P.core.map.face (P.singleCoreDart hs noniso noFour simple len o hw j)) = 3) :
    M.rot (P.singlePinDart hs o hw) = (P.singleCoreDart hs noniso noFour simple len o hw 0).val := by
  let p := P.singlePinDart hs o hw
  let d := P.singleCoreDart hs noniso noFour simple len o hw
  have tp : M.tail p = P.number (.inr (P.actualCounts.visit o)) := P.singlePin_tail hs o hw
  have tn : M.tail (M.rot p) = P.number (.inr (P.actualCounts.visit o)) := (M.tail_rot p).trans tp
  have keep : M.rot p ∈ P.core.darts := by
    by_contra hm
    have same : M.rot p = p := (P.core_spoke_missing_iff_of_one_pin hs (mem_singleFives_iff.mp hw).2
      (P.singlePinName o hw) tn).mp hm
    have hc := M.tail_eq_iff.mp (tp.trans (P.singleCoreDart_tail hs noniso noFour simple len o hw 0).symm)
    have hp : p ∈ P.core.darts := by
      rw [hc.eq_of_left same]
      exact (d 0).property
    exact P.singlePin_missing hs o hw hp
  let a : P.core.Dart := ⟨M.rot p,keep⟩
  have ha : P.core.map.face a ∈ P.core.outer := P.core.outer_of_missing_predecessor a (by
    change M.rot.symm (M.rot p) ∉ P.core.darts
    rw [Equiv.symm_apply_apply]
    exact P.singlePin_missing hs o hw)
  have name : (P.actualIdentification hs noniso).vertex (P.core.map.tail a) = P.actualCounts.visit o :=
    Sum.inr.inj (P.number.injective ((P.coreIndex_tail a).trans tn))
  obtain ⟨j,hj⟩ := ((P.actualLayout hs noniso simple len).singleDarts (P.actualGraph noFour) o hw).surjective
    ⟨a,name⟩
  have eq : d j = a := congrArg Subtype.val hj
  have zero : j = 0 := by
    by_contra hn
    have ho : P.core.map.face (d j) ∈ P.core.outer := by
      rw [eq]
      exact ha
    exact P.singleCoreDart_no_outer hs noniso noFour simple len o hw tri j hn ho
  exact (congrArg Subtype.val (zero ▸ eq)).symm

private theorem singleCoreDart_old_next
    (tri : ∀ j : Fin 4, j ≠ 0 → P.core.map.perimeter
      (P.core.map.face (P.singleCoreDart hs noniso noFour simple len o hw j)) = 3)
    (j : Fin 4) (next : j + 1 ≠ 0) :
    M.rot (P.singleCoreDart hs noniso noFour simple len o hw j).val =
      (P.singleCoreDart hs noniso noFour simple len o hw (j + 1)).val := by
  let d := P.singleCoreDart hs noniso noFour simple len o hw
  have keep : M.rot.symm (d (j + 1)).val ∈ P.core.darts := by
    by_contra h
    exact P.singleCoreDart_no_outer hs noniso noFour simple len o hw tri (j + 1) next
      (P.core.outer_of_missing_predecessor _ h)
  have step : d (j + 1) = P.core.map.rot (d j) :=
    (P.actualLayout hs noniso simple len).singleDarts_next (P.actualGraph noFour) o hw j
  have pre : P.core.map.rot.symm (d (j + 1)) = d j := by rw [step, Equiv.symm_apply_apply]
  have pred := P.core.rot_symm_val_of_retained (d (j + 1)) keep
  have eq : (d j).val = M.rot.symm (d (j + 1)).val :=
    (congrArg Subtype.val pre).symm.trans pred
  exact (congrArg M.rot eq).trans (M.rot.apply_symm_apply _)

/-- The host star starts at the outgoing dart of the chosen outer visit. -/
def singleSpokes : M.FiveSpokes :=
  FiveSpokes.numbered hs (P.singleCoreDart hs noniso noFour simple len o hw 0).val (by
    rw [P.singleCoreDart_tail, P.original_spoke_count hs]
    exact (mem_singleFives_iff.mp hw).1)

theorem singleSpokes_center :
    (P.singleSpokes hs noniso noFour simple len o hw).center =
      P.number (.inr (P.actualCounts.visit o)) :=
  (FiveSpokes.numbered_center _ _ _).trans (P.singleCoreDart_tail hs noniso noFour simple len o hw 0)

theorem singleSpokes_degree :
    Fintype.card {d : D // M.tail d = (P.singleSpokes hs noniso noFour simple len o hw).center} = 5 := by
  rw [P.singleSpokes_center hs noniso noFour simple len o hw, P.original_spoke_count hs]
  exact (mem_singleFives_iff.mp hw).1

variable (tri : ∀ j : Fin 4, j ≠ 0 → P.core.map.perimeter
  (P.core.map.face (P.singleCoreDart hs noniso noFour simple len o hw j)) = 3)

include tri

theorem singleSpokes_core (j : Fin 4) :
    (P.singleSpokes hs noniso noFour simple len o hw).spoke j.castSucc =
      (P.singleCoreDart hs noniso noFour simple len o hw j).val := by
  let d := P.singleCoreDart hs noniso noFour simple len o hw
  have e₀ : M.rot (d 0).val = (d 1).val :=
    P.singleCoreDart_old_next hs noniso noFour simple len o hw tri 0 (by decide)
  have e₁ : M.rot (d 1).val = (d 2).val :=
    P.singleCoreDart_old_next hs noniso noFour simple len o hw tri 1 (by decide)
  have e₂ : M.rot (d 2).val = (d 3).val :=
    P.singleCoreDart_old_next hs noniso noFour simple len o hw tri 2 (by decide)
  unfold singleSpokes
  rw [FiveSpokes.numbered_spoke]
  fin_cases j
  · change (M.rot ^ (0 : ℕ)) (d 0).val = (d 0).val
    simp only [pow_zero, Perm.one_apply]
  · change (M.rot ^ (1 : ℕ)) (d 0).val = (d 1).val
    simpa only [pow_one] using e₀
  · change (M.rot ^ (2 : ℕ)) (d 0).val = (d 2).val
    simp only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply, e₀, e₁]
  · change (M.rot ^ (3 : ℕ)) (d 0).val = (d 3).val
    simp only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply, e₀, e₁, e₂]

theorem singleSpokes_last :
    (P.singleSpokes hs noniso noFour simple len o hw).spoke 4 = P.singlePinDart hs o hw := by
  apply M.rot.injective
  rw [(P.singleSpokes hs noniso noFour simple len o hw).next, show (4 + 1 : Fin 5) = 0 by decide]
  rw [singleSpokes, FiveSpokes.numbered_origin]
  exact (P.singlePin_next hs noniso noFour simple len o hw tri).symm

theorem singleSpokes_neighbor (j : Fin 4) :
    (P.singleSpokes hs noniso noFour simple len o hw).neighbor j.castSucc =
      P.number (.inr ((P.actualLayout hs noniso simple len).singleLink (P.actualGraph noFour) o hw j)) := by
  unfold FiveSpokes.neighbor
  rw [P.singleSpokes_core hs noniso noFour simple len o hw tri,
    (P.actualLayout hs noniso simple len).singleLink_head]
  exact (P.coreIndex_head _).symm

theorem singleSpokes_last_rim :
    (P.singleSpokes hs noniso noFour simple len o hw).neighbor 4 ∈ P.rim := by
  unfold FiveSpokes.neighbor
  rw [P.singleSpokes_last hs noniso noFour simple len o hw tri]
  exact P.singlePin_head_rim hs o hw

theorem singleSpokes_triangle (j : Fin 4) (hj : j ≠ 0) :
    M.perimeter (M.face ((P.singleSpokes hs noniso noFour simple len o hw).spoke j.castSucc)) = 3 := by
  rw [P.singleSpokes_core hs noniso noFour simple len o hw tri]
  exact (P.core_perimeter_of_intact _
    (P.core.intact_of_not_outer _ (P.singleCoreDart_no_outer hs noniso noFour simple len o hw tri j hj))).symm.trans
    (tri j hj)

end Single

end Disc

end FiveMinus.PlaneMap.RotationSystem
