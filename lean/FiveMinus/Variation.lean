module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Variation of a Whitney expansion. Coefficients may already include a
fixed exterior evaluation. Only the parameter inside the patch moves. -/
namespace FiveMinus
open Finset

theorem pow_variation {x : ℝ} (hx : 0 ≤ x) (h5 : x ≤ 5) (n : ℕ) :
    |5 ^ n - x ^ n| ≤ (5 - x) * 6 ^ n := by
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h5 n))]
  induction n with
  | zero => simp [h5]
  | succ n ih =>
    have h : x ^ n ≤ (6 : ℝ) ^ n := pow_le_pow_left₀ hx (by linarith) n
    rw [pow_succ, pow_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h5)]

theorem expansion_variation {ι : Type*} (s : Finset ι) (a : ι → ℝ) (d : ι → ℕ)
    {S x : ℝ} {L : ℕ} (hx : 0 ≤ x) (h5 : x ≤ 5) (hS : 0 ≤ S)
    (ha : ∀ i ∈ s, |a i| ≤ S) (hd : ∀ i ∈ s, d i ≤ L) :
    |(∑ i ∈ s, a i * 5 ^ d i) - ∑ i ∈ s, a i * x ^ d i| ≤
      s.card * (S * ((5 - x) * 6 ^ L)) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (ha i hi) ((pow_variation hx h5 _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hd i hi))
      (sub_nonneg.mpr h5))) (abs_nonneg _) hS

end FiveMinus
