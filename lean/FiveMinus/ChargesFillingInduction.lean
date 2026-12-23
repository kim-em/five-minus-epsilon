module

public import FiveMinus.ChargesSingletonFilling

@[expose] public section

/-! Empty and singleton fillings satisfy their base estimates by direct
edge counts. The larger-order estimate is the induction input. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Split.Filling

open FiveMinus.PlaneMap Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem ofDisc_induction (hs : M.SimpleEdges)
    (minDegree : ∀ x ∉ P.rim, 5 ≤ Nat.card {d : D // M.tail d = x})
    (larger : 2 ≤ P.order → 283 / 100 + rho * P.order ≤ (ofDisc P).score) :
    (ofDisc P).Induction where
  emptyOrder := fun h => by
    change 0 ≤ P.deficiency
    rw [P.empty_deficiency h]
    positivity
  singleOrder := by
    intro h
    have hp : (univ \ P.rim).card = 1 := h
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hp
    have hnot := (Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    have hd := minDegree x hnot
    rw [Nat.card_eq_fintype_card] at hd
    have hd' : (5 : ℤ) ≤ Fintype.card {d : D // M.tail d = x} := by exact_mod_cast hd
    have hc : (0 : ℤ) ≤ (P.singletonChords hs x).card := by positivity
    change 2 ≤ P.deficiency
    rw [P.singleton_deficiency hs hnot h]
    omega
  largerOrder := larger

end FiveMinus.Split.Filling

