module

public import FiveMinus.Theorem
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! The numerical descent from a separator on a capped disc to a bounded disc. -/

namespace FiveMinus
open scoped BigOperators

variable {D : Type*}

/-- A separator on the capped disc has length `s`. Its side away from the cap
gives a balanced child, or its paths in the disc give a finite subdivision.
The cap has at most `(area d + perimeter d + 4) / 2` vertices. The balance
inequalities allow the rounding from a unit-weight triangular face. -/
def SeparatorStep (area perimeter : D → ℕ) (d : D) : Prop :=
  ∃ s : ℕ, s ≤ 4 * (Nat.sqrt ((area d + perimeter d + 4) / 4) + 1) ∧
    ((∃ e : D, area d ≤ 3 * area e + 1 ∧ 3 * area e ≤ 2 * area d + 1 ∧ perimeter e ≤ s) ∨
      ∃ children : Finset D,
        (∀ e ∈ children, 3 * area e ≤ 2 * area d + 1) ∧
        (∑ e ∈ children, area e) = area d ∧
        (∑ e ∈ children, perimeter e) ≤ perimeter d + 2 * s)

private theorem sqrt_N : Real.sqrt (N : ℝ) = 18 * (2 * (A : ℝ) + 1) := by
  push_cast [N]
  exact Real.sqrt_sq (by positivity)

private theorem sqrt_area_lower {n : ℕ} (hn : N ≤ n) :
    18 * (2 * (A : ℝ) + 1) ≤ Real.sqrt (n : ℝ) := by
  rw [← sqrt_N]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hn)

/-- The short cycle bound on a capped disc, in units of the square root
of the area. -/
theorem separator_length_le {n k s : ℕ} (hn : N ≤ n)
    (hk : (k : ℝ) ≤ (21 / 2) * Real.sqrt (n : ℝ))
    (hs : s ≤ 4 * (Nat.sqrt ((n + k + 4) / 4) + 1)) :
    (s : ℝ) ≤ (201 / 100) * Real.sqrt (n : ℝ) := by
  let r := Real.sqrt (n : ℝ)
  have hr : 11000 ≤ r := le_trans (by norm_num [A]) (sqrt_area_lower hn)
  have hrSq : r ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hscale : 11000 * r ≤ r ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ r - 11000 by linarith) (show 0 ≤ r by linarith)]
  let t := Nat.sqrt ((n + k + 4) / 4)
  have hbound : 4 * t ^ 2 ≤ n + k + 4 :=
    (Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)).trans (by omega)
  have hbound' : 4 * (t : ℝ) ^ 2 ≤ (n : ℝ) + k + 4 := by exact_mod_cast hbound
  have ht : (t : ℝ) ≤ (501 / 1000 : ℝ) * r := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    change (k : ℝ) ≤ (21 / 2) * r at hk
    nlinarith only [hbound', hk, hrSq, hscale, hr]
  have hs' : (s : ℝ) ≤ 4 * ((t : ℝ) + 1) := by exact_mod_cast hs
  linarith only [hs', ht, hr]

/-- A piecewise-linear lower bound for both permissible perimeter thresholds. -/
private noncomputable def perimeterThreshold (w : ℝ) : ℝ :=
  18 * w - (103 / 10) * max 0 (w - 1 / 3)

private theorem threshold_le_linear (w : ℝ) : perimeterThreshold w ≤ 18 * w := by
  unfold perimeterThreshold
  linarith [le_max_left (0 : ℝ) (w - 1 / 3)]

private theorem threshold_le_sqrt {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 667 / 1000) :
    perimeterThreshold w ≤ (21 / 2) * Real.sqrt w := by
  have hsq := Real.sq_sqrt h0
  by_cases hw : w ≤ 1 / 3
  · have heq : perimeterThreshold w = 18 * w := by
      unfold perimeterThreshold
      rw [max_eq_left (by linarith : w - 1 / 3 ≤ 0)]
      ring
    rw [heq]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hsq, h0, mul_nonneg h0 (show 0 ≤ 1 / 3 - w by linarith)]
  · have heq : perimeterThreshold w = 6 + (77 / 10) * (w - 1 / 3) := by
      unfold perimeterThreshold
      rw [max_eq_right (by linarith : 0 ≤ w - 1 / 3)]
      ring
    rw [heq]
    have hw' : 0 ≤ w - 1 / 3 := sub_nonneg.mpr (le_of_not_ge hw)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hsq, hw', h1, mul_nonneg hw' (show 0 ≤ 667 / 1000 - w by linarith)]

/-- The total area above one third, counted only for children exceeding
one third, is at most the larger of one child's excess and one third. -/
private theorem sum_excess_le (children : Finset D) (w : D → ℝ)
    (hw : ∀ e ∈ children, 0 ≤ w e) (hmax : ∀ e ∈ children, w e ≤ 667 / 1000)
    (hsum : ∑ e ∈ children, w e = 1) :
    ∑ e ∈ children, max 0 (w e - 1 / 3) ≤ (167 / 500 : ℝ) := by
  classical
  let big := children.filter (fun e => 1 / 3 < w e)
  have hsubset : big ⊆ children := Finset.filter_subset ..
  have hrewrite : ∑ e ∈ children, max 0 (w e - 1 / 3) =
      (∑ e ∈ big, w e) - (big.card : ℝ) * (1 / 3) := by
    calc
      _ = ∑ e ∈ children, if 1 / 3 < w e then w e - 1 / 3 else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : 1 / 3 < w e
        · simp only [he, ite_true, max_eq_right (sub_nonneg.mpr he.le)]
        · simp only [he, ite_false, max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
      _ = ∑ e ∈ big, (w e - 1 / 3) := (Finset.sum_filter ..).symm
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hrewrite]
  by_cases hbig : 2 ≤ big.card
  · have hsum' : ∑ e ∈ big, w e ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun e he _ => hw e he).trans hsum.le
    have hcard : (2 : ℝ) ≤ big.card := by exact_mod_cast hbig
    linarith
  · rcases Nat.eq_zero_or_pos big.card with h | h
    · norm_num [Finset.card_eq_zero.mp h]
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (show big.card = 1 by omega)
      have he' : e ∈ children := hsubset (by simp [he])
      simp only [he, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      linarith [hmax e he']

private theorem exists_child_with_threshold (children : Finset D) (w p : D → ℝ) {r : ℝ}
    (hr : 0 < r) (hw : ∀ e ∈ children, 0 ≤ w e) (hmax : ∀ e ∈ children, w e ≤ 667 / 1000)
    (hsum : ∑ e ∈ children, w e = 1) (hp0 : ∀ e ∈ children, 0 ≤ p e)
    (hp : ∑ e ∈ children, p e ≤ (363 / 25) * r) :
    ∃ e ∈ children, 0 < w e ∧ p e < r * perimeterThreshold (w e) := by
  have hg : (363 / 25 : ℝ) < ∑ e ∈ children, perimeterThreshold (w e) := by
    have hexcess := sum_excess_le children w hw hmax hsum
    simp only [perimeterThreshold, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    linarith
  by_contra! hn
  have hcomp : (∑ e ∈ children, r * perimeterThreshold (w e)) ≤ ∑ e ∈ children, p e := by
    apply Finset.sum_le_sum
    intro e he
    by_cases h : 0 < w e
    · exact hn e he h
    · have hz : w e = 0 := le_antisymm (le_of_not_gt h) (hw e he)
      simpa [hz, perimeterThreshold, max_eq_left (by norm_num : -(1 / 3 : ℝ) ≤ 0)] using hp0 e he
  rw [← Finset.mul_sum] at hcomp
  have := mul_lt_mul_of_pos_left hg hr
  linarith

/-- A short separator gives a child with smaller area satisfying both
the perimeter and the linear density invariant. -/
theorem separatorStep_descend {area perimeter : D → ℕ} {d : D}
    (hn : N < area d) (hk : (perimeter d : ℝ) ≤ (21 / 2) * Real.sqrt (area d : ℝ))
    (hsep : SeparatorStep area perimeter d) :
    ∃ e, area e < area d ∧
      (perimeter e : ℝ) ≤ (21 / 2) * Real.sqrt (area e : ℝ) ∧ (2 * A + 1) * perimeter e < area e := by
  obtain ⟨s, hs, hcases⟩ := hsep
  let n := area d
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := lt_of_lt_of_le (by norm_num [A]) (sqrt_area_lower hn.le)
  have hnLarge : (1000 : ℝ) ≤ n := by
    exact_mod_cast (show 1000 ≤ n from le_trans (by norm_num [N, A]) hn.le)
  have hn0 : (0 : ℝ) < n := by linarith
  have hrSq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have hs' : (s : ℝ) ≤ (201 / 100) * r := separator_length_le hn.le hk hs
  have hscale : 18 * (2 * (A : ℝ) + 1) ≤ r := sqrt_area_lower hn.le
  have harea_lt {m : ℕ} (hbal : 3 * m ≤ 2 * n + 1) : m < n := by
    have h : 1000 ≤ n := by exact_mod_cast hnLarge
    omega
  have hdense {m p : ℕ} (hp : (p : ℝ) < r * (18 * ((m : ℝ) / n))) :
      (2 * A + 1) * p < m := by
    have hmul : (p : ℝ) * r < 18 * m := by
      calc
        (p : ℝ) * r < r * (18 * ((m : ℝ) / n)) * r := mul_lt_mul_of_pos_right hp hr
        _ = 18 * m := by
          calc
            _ = 18 * ((m : ℝ) / n) * r ^ 2 := by ring
            _ = 18 * m := by rw [hrSq, mul_assoc, div_mul_cancel₀ _ hn0.ne']
    have hmul' := mul_lt_mul_of_pos_right hmul (show 0 < 2 * (A : ℝ) + 1 by positivity)
    have hle := mul_le_mul_of_nonneg_left hscale (show 0 ≤ (p : ℝ) by positivity)
    exact_mod_cast (show (2 * (A : ℝ) + 1) * (p : ℝ) < m by nlinarith only [hmul', hle])
  rcases hcases with ⟨e, he, hebal, hep⟩ | ⟨children, hbal, harea, hperimeter⟩
  · have he' : (n : ℝ) ≤ 3 * area e + 1 := by exact_mod_cast he
    have hper : (perimeter e : ℝ) ≤ (201 / 100) * r :=
      (show (perimeter e : ℝ) ≤ s by exact_mod_cast hep).trans hs'
    have hratio : (1 / 4 : ℝ) ≤ (area e : ℝ) / n :=
      (le_div_iff₀ hn0).mpr (by linarith)
    have hsq : (r / 2) ^ 2 ≤ (area e : ℝ) := by
      have := (le_div_iff₀ hn0).mp hratio
      nlinarith only [this, hrSq]
    have hroot : r / 2 ≤ Real.sqrt (area e : ℝ) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rwa [Real.sq_sqrt (by positivity)]
    refine ⟨e, harea_lt hebal, by linarith [hr.le], hdense ?_⟩
    have := mul_le_mul_of_nonneg_left hratio hr.le
    linarith [this, hr]
  · let w (e : D) : ℝ := (area e : ℝ) / n
    have hw (e : D) : 0 ≤ w e := div_nonneg (Nat.cast_nonneg _) hn0.le
    have hmax (e : D) (he : e ∈ children) : w e ≤ 667 / 1000 := by
      have h : 3 * (area e : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hbal e he
      apply (div_le_iff₀ hn0).mpr
      linarith
    have hsum : ∑ e ∈ children, w e = 1 := by
      unfold w
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, harea]
      exact mul_inv_cancel₀ hn0.ne'
    have hperimeter' : (∑ e ∈ children, (perimeter e : ℝ)) ≤ (perimeter d : ℝ) + 2 * s := by
      exact_mod_cast hperimeter
    have hp : (∑ e ∈ children, (perimeter e : ℝ)) ≤ (363 / 25) * r := by
      change (perimeter d : ℝ) ≤ (21 / 2) * r at hk
      linarith
    obtain ⟨e, he, _, hpe⟩ := exists_child_with_threshold children w
      (fun e => (perimeter e : ℝ)) hr (fun e _ => hw e) hmax hsum (fun _ _ => by positivity) hp
    refine ⟨e, harea_lt (hbal e he), ?_, hdense (hpe.trans_le
      (mul_le_mul_of_nonneg_left (threshold_le_linear _) hr.le))⟩
    have hroot : r * Real.sqrt (w e) = Real.sqrt (area e : ℝ) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n)]
      congr 1
      rw [mul_comm, div_mul_cancel₀ _ hn0.ne']
    calc
      (perimeter e : ℝ) ≤ r * perimeterThreshold (w e) := hpe.le
      _ ≤ r * ((21 / 2) * Real.sqrt (w e)) :=
        mul_le_mul_of_nonneg_left (threshold_le_sqrt (hw e) (hmax e he)) hr.le
      _ = (21 / 2) * Real.sqrt (area e : ℝ) := by rw [mul_left_comm, hroot]

/-- Starting with the complement of a triangular face, successive separator
steps produce a disc of bounded area and perimeter above the linear area bound.
The family `D` can consist of all candidate discs in one triangulated sphere. -/
theorem boundedDisc_of_separator (area perimeter : D → ℕ)
    (split : ∀ d, N < area d → SeparatorStep area perimeter d)
    (d : D) (hn : N ≤ area d) (hk : perimeter d = 3) :
    ∃ e, area e ≤ N ∧ perimeter e ≤ K ∧ (2 * A + 1) * perimeter e < area e := by
  have descend (d : D) (hperimeter : (perimeter d : ℝ) ≤ (21 / 2) * Real.sqrt (area d : ℝ))
      (hdense : (2 * A + 1) * perimeter d < area d) :
      ∃ e, area e ≤ N ∧ perimeter e ≤ K ∧ (2 * A + 1) * perimeter e < area e := by
    induction d using (measure area).wf.induction with
    | h d ih =>
      by_cases hlarge : N < area d
      · obtain ⟨e, hlt, hePerimeter, heDense⟩ := separatorStep_descend hlarge hperimeter (split d hlarge)
        exact ih e hlt hePerimeter heDense
      · have hsmall : area d ≤ N := Nat.le_of_not_gt hlarge
        have hr : Real.sqrt (area d : ℝ) ≤ 18 * (2 * (A : ℝ) + 1) := by
          rw [← sqrt_N]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall)
        have hK : (perimeter d : ℝ) ≤ (K : ℝ) := by
          calc
            (perimeter d : ℝ) ≤ (21 / 2) * Real.sqrt (area d : ℝ) := hperimeter
            _ ≤ (21 / 2) * (18 * (2 * (A : ℝ) + 1)) := mul_le_mul_of_nonneg_left hr (by norm_num)
            _ = (K : ℝ) := by norm_num [K, A]
        exact ⟨d, hsmall, by exact_mod_cast hK, hdense⟩
  apply descend d
  · calc
      (perimeter d : ℝ) = 3 := by rw [hk]; norm_num
      _ ≤ (21 / 2) * (18 * (2 * (A : ℝ) + 1)) := by norm_num [A]
      _ ≤ (21 / 2) * Real.sqrt (area d : ℝ) := mul_le_mul_of_nonneg_left (sqrt_area_lower hn) (by norm_num)
  · rw [hk]
    exact lt_of_lt_of_le (by norm_num [A, N]) hn

end FiveMinus
