module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-! The critical-skeleton area estimate and its passage to triangulated discs
inside a fixed host sphere. The extraction hypothesis supplies the skeleton
data for a positive-order disc without a reserve. -/

namespace FiveMinus.Area

open scoped BigOperators

universe u

def rho : ℚ := 1 / 320

def rimWeight (perimeter : ℕ) : ℚ :=
  if perimeter = 3 then 0 else (perimeter : ℚ) - 19 / 5

theorem rimWeight_nonneg {perimeter : ℕ} (minimum : 3 ≤ perimeter) :
    0 ≤ rimWeight perimeter := by
  by_cases triangle : perimeter = 3
  · simp [rimWeight, triangle]
  · have four : (4 : ℚ) ≤ perimeter := by
      exact_mod_cast (show 4 ≤ perimeter by omega)
    rw [rimWeight, ite_eq_right triangle]
    linarith

theorem rimWeight_le_sub_three (perimeter : ℕ) :
    rimWeight perimeter ≤ (perimeter : ℚ) - 3 := by
  by_cases triangle : perimeter = 3
  · norm_num [rimWeight, triangle]
  · rw [rimWeight, ite_eq_right triangle]
    linarith

def defect (perimeter order edges : ℕ) : ℚ := (edges : ℚ) - perimeter - 3 * order

def discountedDefect (perimeter order edges longFaces : ℕ) : ℚ :=
  defect perimeter order edges + 4 / 5 * longFaces

def longFaceCount {Disc : Type u} (k : Disc → ℕ) {faceCount : ℕ}
    (face : Fin faceCount → Disc) : ℕ :=
  (Finset.univ.filter fun i => 4 ≤ k (face i)).card

/-- An extracted skeleton and the triangulated discs filling its inner faces.
The Euler identities use the original rim, and the lower bounds are the
chord, singleton and positive-order cases of the critical-disc estimate. -/
structure Skeleton {Disc : Type u} (n k m : Disc → ℕ) (d : Disc) where
  order : ℕ
  edges : ℕ
  faceCount : ℕ
  face : Fin faceCount → Disc
  faceCount_eq : faceCount + k d + order = edges + 1
  area_eq : ∑ i, n (face i) = n d
  interior_eq : order + ∑ i, m (face i) = m d
  discounted_eq : discountedDefect (k d) order edges (longFaceCount k face) =
    (k d : ℚ) - 3 - ∑ i, rimWeight (k (face i))
  chord_bound : order = 0 → 1 ≤ defect (k d) order edges
  singleton_bound : order = 1 → 2 ≤ defect (k d) order edges

/-- A skeleton with the large-order inequality proved. -/
structure CriticalSkeleton {Disc : Type u} (n k m : Disc → ℕ) (d : Disc)
    extends Skeleton n k m d where
  area_bound : 2 ≤ order →
    283 / 100 + rho * order ≤ discountedDefect (k d) order edges (longFaceCount k face)

namespace CriticalSkeleton

variable {Disc : Type u} {n k m : Disc → ℕ} {d : Disc} (s : CriticalSkeleton n k m d)

theorem discounted_lower :
    1 + rho * s.order ≤ discountedDefect (k d) s.order s.edges (longFaceCount k s.face) := by
  have discount : 0 ≤ (4 / 5 : ℚ) * longFaceCount k s.face := by positivity
  by_cases zero : s.order = 0
  · have bound := s.chord_bound zero
    unfold discountedDefect
    rw [zero] at bound ⊢
    norm_num
    linarith
  · by_cases one : s.order = 1
    · have bound := s.singleton_bound one
      unfold discountedDefect
      rw [one] at bound ⊢
      norm_num [rho]
      linarith
    · have bound := s.area_bound (by omega)
      linarith

/-- A positive-order critical skeleton leaves at most the rim length minus five
for its bounded face weights. -/
theorem faceWeight_le_of_order_pos (positive : 0 < s.order) :
    (∑ i, rimWeight (k (s.face i))) ≤ (k d : ℚ) - 5 := by
  have discountNonneg : (0 : ℚ) ≤ 4 / 5 * longFaceCount k s.face := by positivity
  have scoreLower : 2 ≤ discountedDefect (k d) s.order s.edges (longFaceCount k s.face) := by
    by_cases one : s.order = 1
    · unfold discountedDefect
      linarith [s.singleton_bound one]
    · have h := s.area_bound (by omega)
      have nonneg : 0 ≤ rho * (s.order : ℚ) := by unfold rho; positivity
      linarith
  rw [s.discounted_eq] at scoreLower
  linarith

theorem faceCount_ge_two : 2 ≤ s.faceCount := by
  by_contra! tooFew
  have count : (s.faceCount : ℚ) ≤ 1 := by
    exact_mod_cast (show s.faceCount ≤ 1 by omega)
  have long : (longFaceCount k s.face : ℚ) ≤ s.faceCount := by
    exact_mod_cast (show longFaceCount k s.face ≤ s.faceCount by
      simpa [longFaceCount] using Finset.card_filter_le Finset.univ (fun i => 4 ≤ k (s.face i)))
  have euler : (s.faceCount : ℚ) + k d + s.order = (s.edges : ℚ) + 1 := by
    exact_mod_cast s.faceCount_eq
  -- With at most one face, Euler limits the discount to less than one.
  have budget := s.discounted_lower
  unfold discountedDefect defect at budget
  have orderNonneg : 0 ≤ (s.order : ℚ) := by positivity
  have rhoOrderNonneg : 0 ≤ rho * (s.order : ℚ) := by unfold rho; positivity
  linarith

theorem face_area_lt (rimMin : ∀ p, 3 ≤ k p)
    (triangleCount : ∀ p, n p + 2 = 2 * m p + k p) (i : Fin s.faceCount) :
    n (s.face i) < n d := by
  let : Nontrivial (Fin s.faceCount) := Fin.nontrivial_iff_two_le.mpr s.faceCount_ge_two
  obtain ⟨j, different⟩ := exists_ne i
  have positive : 0 < n (s.face j) := by
    have := rimMin (s.face j)
    have := triangleCount (s.face j)
    omega
  have leSum : n (s.face j) ≤ ∑ l ∈ Finset.univ.erase i, n (s.face l) :=
    Finset.single_le_sum (f := fun l => n (s.face l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨different, Finset.mem_univ j⟩)
  calc
    n (s.face i) < (∑ l ∈ Finset.univ.erase i, n (s.face l)) + n (s.face i) := by omega
    _ = ∑ l, n (s.face l) := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    _ = n d := s.area_eq

private theorem weight_budget :
    rho * s.order + ∑ i, rimWeight (k (s.face i)) ≤ (k d : ℚ) - 4 := by
  have bound := s.discounted_lower
  rw [s.discounted_eq] at bound
  linarith

private theorem perimeter_ge_four (s : CriticalSkeleton n k m d) (rimMin : ∀ p, 3 ≤ k p) :
    4 ≤ k d := by
  have sumNonneg : 0 ≤ ∑ i, rimWeight (k (s.face i)) :=
    Finset.sum_nonneg fun i _ => rimWeight_nonneg (rimMin (s.face i))
  have orderNonneg : 0 ≤ rho * (s.order : ℚ) := by unfold rho; positivity
  exact_mod_cast (show (4 : ℚ) ≤ k d by linarith [s.weight_budget])

theorem face_perimeter_lt (rimMin : ∀ p, 3 ≤ k p) (i : Fin s.faceCount) :
    k (s.face i) < k d := by
  by_contra! reversed
  have four := s.perimeter_ge_four rimMin
  have faceWeight : rimWeight (k (s.face i)) ≤ ∑ j, rimWeight (k (s.face j)) :=
    Finset.single_le_sum (fun j _ => rimWeight_nonneg (rimMin (s.face j))) (Finset.mem_univ i)
  have orderNonneg : 0 ≤ rho * (s.order : ℚ) := by unfold rho; positivity
  have castReversed : (k d : ℚ) ≤ k (s.face i) := by exact_mod_cast reversed
  have selected : rimWeight (k (s.face i)) = (k (s.face i) : ℚ) - 19 / 5 := by
    rw [rimWeight, ite_eq_right (show k (s.face i) ≠ 3 by omega)]
  rw [selected] at faceWeight
  linarith [s.weight_budget]

theorem order_add_weight_le (rimMin : ∀ p, 3 ≤ k p) :
    rho * s.order + ∑ i, rimWeight (k (s.face i)) ≤ rimWeight (k d) := by
  have four := s.perimeter_ge_four rimMin
  rw [rimWeight, ite_eq_right (show k d ≠ 3 by omega)]
  linarith [s.weight_budget]

end CriticalSkeleton

variable {Disc : Type u} {n k m : Disc → ℕ} {reserve : Disc → Prop}

/-- In a disc with no positive-order reserve within the prescribed bounds,
the critical-skeleton inequality telescopes over the inner face discs. -/
theorem interior_le_weight {N K : ℕ} (rimMin : ∀ d, 3 ≤ k d)
    (triangleCount : ∀ d, n d + 2 = 2 * m d + k d)
    (extract : ∀ d, 0 < m d → ¬ reserve d → Nonempty (CriticalSkeleton n k m d))
    (noReserve : ∀ d, n d ≤ N → k d ≤ K → 0 < m d → ¬ reserve d)
    (d : Disc) (hn : n d ≤ N) (hk : k d ≤ K) : rho * m d ≤ rimWeight (k d) := by
  suffices ∀ a (p : Disc), n p = a → n p ≤ N → k p ≤ K → rho * m p ≤ rimWeight (k p) from
    this (n d) d rfl hn hk
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro p area hn hk
    by_cases zero : m p = 0
    · simpa [zero] using rimWeight_nonneg (rimMin p)
    have positive : 0 < m p := Nat.pos_of_ne_zero zero
    obtain ⟨s⟩ := extract p positive (noReserve p hn hk positive)
    have childBound (i : Fin s.faceCount) : rho * m (s.face i) ≤ rimWeight (k (s.face i)) := by
      have lessArea := s.face_area_lt rimMin triangleCount i
      have lessPerimeter := s.face_perimeter_lt rimMin i
      exact ih _ (lessArea.trans_le area.le) _ rfl (lessArea.le.trans hn) (lessPerimeter.le.trans hk)
    calc
      rho * m p = rho * s.order + ∑ i, rho * m (s.face i) := by
        rw [← s.interior_eq, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
      _ ≤ rho * s.order + ∑ i, rimWeight (k (s.face i)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => childBound i)
      _ ≤ rimWeight (k p) := s.order_add_weight_le rimMin

theorem area_le_of_no_bounded_reserve {N K : ℕ} (rimMin : ∀ d, 3 ≤ k d)
    (triangleCount : ∀ d, n d + 2 = 2 * m d + k d)
    (extract : ∀ d, 0 < m d → ¬ reserve d → Nonempty (CriticalSkeleton n k m d))
    (noReserve : ∀ d, n d ≤ N → k d ≤ K → 0 < m d → ¬ reserve d)
    (d : Disc) (hn : n d ≤ N) (hk : k d ≤ K) : n d ≤ (2 * 320 + 1) * k d := by
  have interior := interior_le_weight rimMin triangleCount extract noReserve d hn hk
  have weight := rimWeight_le_sub_three (k d)
  have rationalBound : (m d : ℚ) ≤ (320 : ℚ) * k d := by
    norm_num [rho] at interior ⊢
    linarith
  have bound : m d ≤ 320 * k d := by exact_mod_cast rationalBound
  have count := triangleCount d
  norm_num at bound ⊢
  omega

/-- A disc exceeding the area-to-perimeter threshold guarantees a reserve
of positive order within the initial area and perimeter bounds. -/
theorem exists_bounded_reserve {N K : ℕ} (rimMin : ∀ d, 3 ≤ k d)
    (triangleCount : ∀ d, n d + 2 = 2 * m d + k d)
    (extract : ∀ d, 0 < m d → ¬ reserve d → Nonempty (CriticalSkeleton n k m d))
    (d : Disc) (hn : n d ≤ N) (hk : k d ≤ K) (large : (2 * 320 + 1) * k d < n d) :
    ∃ patch, n patch ≤ N ∧ k patch ≤ K ∧ 0 < m patch ∧ reserve patch := by
  by_contra! absent
  exact (not_lt_of_ge (area_le_of_no_bounded_reserve rimMin triangleCount extract absent d hn hk)) large

end FiveMinus.Area
