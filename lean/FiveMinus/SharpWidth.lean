module

public import FiveMinus.IntegerWidth
public import FiveMinus.RoundedWidth

@[expose] public section

namespace FiveMinus

/-- The smaller rank of proper rim partitions compensates for using the
whole patch to bound the variation and column norm. -/
theorem exact_le_integerWidth (n l z : ℕ) (hn : n = 133125444)
    (hl : l = n + 3) (hz : 10 ≤ z) :
    1 / (5 * ((n : ℝ) + 4) * (↑(9 * z : ℕ) : ℝ) * 40 ^ (n / 2 * (9 * z))) ≤
      integerWidth (4 * z) (40 ^ l) (mass l) := by
  have hmass : mass l ≤ (40 : ℝ) ^ (2 * l) := by
    rw [mass, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hexp : 2 * l + l * (4 * z - 1) ≤ n / 2 * (9 * z) := by
    have hpos : 1 ≤ 4 * z := by omega
    have heq : 2 * l + l * (4 * z - 1) = (4 * z + 1) * l := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.add_mul, one_mul, mul_comm (4 * z) l]
      have := Nat.mul_le_mul_left l hpos
      simp only [Nat.mul_one] at this
      omega
    rw [heq, hl, hn]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have hzpos : 0 < z := by omega
  have hnpos : 0 < n := by omega
  have hpref : 2 * (↑(4 * z : ℕ) : ℝ) ≤
      5 * ((n : ℝ) + 4) * (↑(9 * z : ℕ) : ℝ) := by
    push_cast
    have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hznonneg : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    nlinarith [mul_nonneg hnnonneg hznonneg]
  unfold integerWidth
  apply div_le_div_of_nonneg_left zero_le_one
  · have := mass_ge l
    positivity
  calc
    _ ≤ 2 * (↑(4 * z : ℕ) : ℝ) * 40 ^ (2 * l) * (40 ^ l) ^ (4 * z - 1) := by
      gcongr
    _ = 2 * (↑(4 * z : ℕ) : ℝ) * 40 ^ (2 * l + l * (4 * z - 1)) := by
      rw [pow_add, pow_mul (40 : ℝ) l (4 * z - 1), mul_assoc]
    _ ≤ _ := by
      gcongr
      norm_num

end FiveMinus
