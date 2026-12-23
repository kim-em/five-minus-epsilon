module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace FiveMinus

/-- The rounded width in the theorem follows from the exact denominator.
All powers of substantial size are compared symbolically. -/
theorem rounded_le_exact (n r : ℕ) (hn : n = 133125444) (hr : r = 3 ^ 121148) :
    1 / (10 : ℝ) ^ (10 ^ (10 ^ 5 : ℕ) : ℕ) ≤
      1 / (5 * ((n : ℝ) + 4) * r * 40 ^ (n / 2 * r)) := by
  generalize he0 : (60574 : ℕ) = e
  have hr_le : r ≤ 10 ^ e := by
    calc
      r = (3 ^ 2 : ℕ) ^ e := by
        rw [hr, ← pow_mul]
        congr 1
        rw [← he0]
      _ ≤ 10 ^ e := Nat.pow_le_pow_left (by decide) _
  have hc : 5 * ((n : ℝ) + 4) ≤ (10 : ℝ) ^ 9 := by rw [hn]; norm_num
  have ht : 2 * (n / 2 * r) ≤ 10 ^ 9 * 10 ^ e := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (by rw [hn]; decide) hr_le
  have he : 9 + e + 2 * (n / 2 * r) ≤ 10 ^ (10 ^ 5 : ℕ) := by
    calc
      _ ≤ 10 ^ 9 * 10 ^ e + 10 ^ 9 * 10 ^ e := by
        apply Nat.add_le_add _ ht
        calc
          9 + e ≤ 10 ^ 9 := by rw [← he0]; decide
          _ ≤ 10 ^ 9 * 10 ^ e := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
      _ = 2 * 10 ^ (9 + e) := by rw [two_mul, pow_add]
      _ ≤ 10 ^ (9 + e + 1) := by
        rw [pow_succ, mul_comm 2]
        exact Nat.mul_le_mul_left _ (by decide)
      _ ≤ 10 ^ (10 ^ 5 : ℕ) := Nat.pow_le_pow_right (by decide) (by rw [← he0]; decide)
  have hR : (r : ℝ) ≤ 10 ^ e := by exact_mod_cast hr_le
  have hr_pos : 0 < r := by rw [hr]; positivity
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  calc
    _ ≤ (10 : ℝ) ^ 9 * 10 ^ e * (10 ^ 2) ^ (n / 2 * r) := by
      gcongr
      norm_num
    _ = (10 : ℝ) ^ (9 + e + 2 * (n / 2 * r)) := by
      rw [pow_add, pow_add]
      exact congrArg (fun y : ℝ => 10 ^ 9 * 10 ^ e * y)
        (pow_mul (10 : ℝ) 2 (n / 2 * r)).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

end FiveMinus
