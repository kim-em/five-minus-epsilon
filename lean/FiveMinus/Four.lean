module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The four-fives obstruction from the values of its attachment tests. -/

namespace FiveMinus
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- The event with pivot `p` requires equality to the first set and inequality
to the second. A star imposes inequality between a new vertex and its spokes. -/
structure AttachmentTests (α : Type*) [DecidableEq α] where
  base : ℝ
  event : α → Finset α → Finset α → ℝ
  star : Finset α → ℝ
  empty_event : ∀ p, event p ∅ ∅ = base
  nonneg : ∀ p E U, 0 ≤ event p E U
  split : ∀ p E U q, event p E U = event p (insert q E) U + event p E (insert q U)
  empty_star : star ∅ = 5 * base
  star_insert : ∀ p B, p ∉ B → star B = star (insert p B) + event p ∅ B

namespace AttachmentTests

variable (T : AttachmentTests α)

def unequal (p : α) (B : Finset α) : ℝ := T.event p ∅ B

private theorem event_antitone (p : α) (E : Finset α) : Antitone (T.event p E) := by
  apply Finset.antitone_iff_forall_insert_le.mpr
  intro U q _
  linarith only [T.split p E U q, T.nonneg p (insert q E) U]

private theorem unequal_antitone (p : α) : Antitone (T.unequal p) := T.event_antitone p ∅

private theorem star_antitone : Antitone T.star := by
  apply Finset.antitone_iff_forall_insert_le.mpr
  intro B p hp
  linarith only [T.star_insert p B hp, T.nonneg p ∅ B]

private theorem star_lower (B : Finset α) : (5 - (B.card : ℝ)) * T.base ≤ T.star B := by
  induction B using Finset.induction_on with
  | empty => simpa using T.empty_star.ge
  | @insert p B hp ih =>
    have hcost : T.unequal p B ≤ T.base := by
      simpa [unequal, T.empty_event] using T.unequal_antitone p (empty_subset B)
    change T.event p ∅ B ≤ T.base at hcost
    rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hcost, T.star_insert p B hp]

/-- Additional spokes with zero inequality values preserve the star value. -/
theorem star_union_eq (B C : Finset α) (hzero : ∀ p ∈ C, T.unequal p B = 0) :
    T.star (C ∪ B) = T.star B := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert p C hp ih =>
    have hprev := ih (fun q hq => hzero q (mem_insert_of_mem hq))
    rw [insert_union]
    by_cases hmem : p ∈ C ∪ B
    · simpa [insert_eq_of_mem hmem] using hprev
    have hle : T.unequal p (C ∪ B) ≤ T.unequal p B := T.unequal_antitone p subset_union_right
    have hcost : T.event p ∅ (C ∪ B) = 0 :=
      le_antisymm (hle.trans (hzero p (mem_insert_self _ _)).le) (T.nonneg _ _ _)
    linarith only [T.star_insert p (C ∪ B) hmem, hcost, hprev]

end AttachmentTests

/-- All spokes in the zero star can be added to the central star at zero cost.
The central star has at least two choices per outside colouring. -/
theorem four_fives_obstruction (T : AttachmentTests α) (A B : Finset α)
    (hbase : 0 < T.base) (cardA : A.card ≤ 3)
    (free : ∀ p ∈ B, T.unequal p A = 0) (zero_star : T.star B = 0) : False := by
  have hthree : (A.card : ℝ) ≤ 3 := by exact_mod_cast cardA
  have hpositive : 0 < T.star A := by
    have h := T.star_lower A
    nlinarith only [hbase, h, mul_nonneg (sub_nonneg.mpr hthree) hbase.le]
  have hfull := T.star_union_eq A B free
  have hle : T.star (B ∪ A) ≤ T.star B := T.star_antitone subset_union_left
  linarith only [hpositive, hfull, hle, zero_star]

end FiveMinus
