module

public import FiveMinus.Width

@[expose] public section

/-! The interval supplied by an integer reserve with a unit empty column. -/

noncomputable section
namespace FiveMinus

open Finset

def integerWidth (R : ℕ) (M T : ℝ) : ℝ :=
  1 / (2 * R * T * M ^ (R - 1))

theorem integerWidth_pos {R : ℕ} {M T : ℝ} (hR : 0 < R) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    0 < integerWidth R M T := by
  unfold integerWidth
  positivity

theorem integerWidth_le_one {R : ℕ} {M T : ℝ} (hR : 0 < R) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    integerWidth R M T ≤ 1 := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp : 1 ≤ M ^ (R - 1) := one_le_pow₀ hM
  rw [integerWidth, div_le_iff₀ (by positivity), one_mul]
  calc
    (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
    _ ≤ 2 * R * T * M ^ (R - 1) := by gcongr; norm_num

theorem integerWidth_control {R : ℕ} {M T x : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hT : 1 ≤ T) (hx : 5 - integerWidth R M T ≤ x) :
    (5 - x) * T * (R * M ^ (R - 1)) ≤ 1 / 2 := by
  have hpos : 0 < (R : ℝ) * T * M ^ (R - 1) := by positivity
  calc
    _ ≤ integerWidth R M T * T * (R * M ^ (R - 1)) := by gcongr; linarith
    _ = _ := by unfold integerWidth; field_simp

/-- The total error comes only from the original column and the nonempty
tests. Each has a bounded integer coefficient and their number is at most R. -/
theorem integer_transfer {I : Type*} [Fintype I] {R : ℕ} {M T S x : ℝ}
    (size : Fintype.card I + 1 ≤ R) (hM : 1 ≤ M) (hT : 1 ≤ T) (hs : 0 < S)
    (hx : 5 - integerWidth R M T ≤ x) (h5 : x ≤ 5)
    {f : ℝ → ℝ} (g : I → ℝ → ℝ)
    (hf : |f 5 - f x| ≤ S * ((5 - x) * T))
    (hg : ∀ i, |g i 5 - g i x| ≤ S * ((5 - x) * T))
    (q b : ℕ) (w : I → ℕ) (hb : 0 < b)
    (hqM : (q : ℝ) ≤ M ^ (R - 1)) (hwM : ∀ i, (w i : ℝ) ≤ M ^ (R - 1))
    (reserve : (q : ℝ) * f 5 = (b : ℝ) * S + ∑ i, (w i : ℝ) * g i 5)
    (smaller : ∀ i, 0 ≤ g i x) :
    S / 2 ≤ (q : ℝ) * f x := by
  let D := S * ((5 - x) * T)
  let B := M ^ (R - 1)
  have hd : 0 ≤ D := by
    have := sub_nonneg.mpr h5
    unfold D
    positivity
  have hqerr : (q : ℝ) * (f 5 - f x) ≤ B * D :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf) (Nat.cast_nonneg q)).trans
      (mul_le_mul_of_nonneg_right hqM hd)
  have hwerr (i : I) : -(B * D) ≤ (w i : ℝ) * g i 5 := by
    have hi : -D ≤ g i 5 - g i x := (abs_le.mp (hg i)).1
    have hi' : -D ≤ g i 5 := by linarith [smaller i]
    linarith [mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α := ℝ) (w i)),
      mul_le_mul_of_nonneg_right (hwM i) hd]
  have hsum := sum_le_sum (s := univ) (fun i _ => hwerr i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hsize : (Fintype.card I : ℝ) + 1 ≤ R := by exact_mod_cast size
  have hgrow := mul_le_mul_of_nonneg_right hsize (show 0 ≤ B * D by
    unfold B
    positivity)
  have hcontrol : (R : ℝ) * (B * D) ≤ S / 2 := by
    calc
      _ = S * ((5 - x) * T * (R * B)) := by unfold D; ring
      _ ≤ S * (1 / 2) :=
        mul_le_mul_of_nonneg_left (integerWidth_control (by omega) hM hT hx) hs.le
      _ = _ := by ring
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  linarith [mul_le_mul_of_nonneg_right hb' hs.le]

end FiveMinus
