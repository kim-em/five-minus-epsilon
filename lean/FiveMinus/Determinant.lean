module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Bounds on the weights in a solution supported by independent integer columns. -/

noncomputable section
namespace FiveMinus
open Matrix

def cramerBound (R : ℕ) (M : ℝ) : ℝ := (R.factorial : ℝ) * M ^ R

theorem one_le_cramerBound (R : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    1 ≤ cramerBound R M := by
  have hf : (1 : ℝ) ≤ (R.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos R
  simpa [cramerBound] using
    mul_le_mul hf (one_le_pow₀ hM : 1 ≤ M ^ R) (zero_le_one' ℝ)
      (zero_le_one.trans hf)

private theorem det_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℕ} {M : ℝ} (hR : Fintype.card ι ≤ R) (hM : 1 ≤ M)
    (A : Matrix ι ι ℝ) (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ cramerBound R M := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
  have hf : (Fintype.card ι).factorial ≤ R.factorial := Nat.factorial_le hR
  calc
    |A.det| ≤ cramerBound (Fintype.card ι) M := by simpa [cramerBound, nsmul_eq_mul] using h
    _ ≤ cramerBound R M := by
      unfold cramerBound
      exact mul_le_mul (by exact_mod_cast hf) (pow_le_pow_right₀ hM hR)
        (pow_nonneg (zero_le_one.trans hM) _) (Nat.cast_nonneg _)

private theorem int_det_cast {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    (A.det : ℝ) = (A.map (fun a : ℤ => (a : ℝ))).det :=
  (Int.castRingHom ℝ).map_det A

private theorem one_le_abs_int_cast {a : ℤ} (ha : a ≠ 0) : 1 ≤ |(a : ℝ)| := by
  exact_mod_cast Int.one_le_abs ha

/-- Cramer's rule bounds each weight, and gives a positive lower bound on each
strictly positive weight. -/
theorem cramer_weight_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℕ} {M : ℝ} (hR : Fintype.card ι ≤ R) (hM : 1 ≤ M)
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (w : ι → ℝ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ M) (hb : ∀ i, |(b i : ℝ)| ≤ M)
    (hdet : A.det ≠ 0)
    (hw : A.map (fun a : ℤ => (a : ℝ)) *ᵥ w = fun i => (b i : ℝ)) :
    ∀ j, |w j| ≤ cramerBound R M ∧ (0 < w j → 1 / cramerBound R M ≤ w j) := by
  intro j
  let C := A.updateCol j b
  let A' := A.map (fun a : ℤ => (a : ℝ))
  have hC : ∀ i k, |(C i k : ℝ)| ≤ M := by
    intro i k
    rw [show C = A.updateCol j b from rfl, updateCol_apply]
    split_ifs
    · exact hb i
    · exact hA i k
  have hdA : |(A.det : ℝ)| ≤ cramerBound R M := by
    rw [int_det_cast]
    exact det_bound hR hM A' hA
  have hdC : |(C.det : ℝ)| ≤ cramerBound R M := by
    rw [int_det_cast]
    exact det_bound hR hM _ hC
  have hratio : (C.det : ℝ) = (A.det : ℝ) * w j := by
    have hcramer : A'.cramer (fun i => (b i : ℝ)) = A'.det • w := by
      rw [cramer_eq_adjugate_mulVec, ← hw, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec]
    have h := congrFun hcramer j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [int_det_cast A, int_det_cast C, show C = A.updateCol j b from rfl, map_updateCol]
    exact h
  have habs : |(C.det : ℝ)| = |(A.det : ℝ)| * |w j| := by rw [hratio, abs_mul]
  have hdenom := one_le_abs_int_cast hdet
  constructor
  · calc
      |w j| = 1 * |w j| := (one_mul _).symm
      _ ≤ |(A.det : ℝ)| * |w j| := mul_le_mul_of_nonneg_right hdenom (abs_nonneg _)
      _ = |(C.det : ℝ)| := habs.symm
      _ ≤ cramerBound R M := hdC
  · intro hp
    have hn : C.det ≠ 0 := by
      intro hz
      rw [hz, Int.cast_zero, abs_zero, abs_of_pos hp] at habs
      exact (mul_pos (zero_lt_one.trans_le hdenom) hp).ne' habs.symm
    apply (div_le_iff₀ (zero_lt_one.trans_le (one_le_cramerBound R hM))).mpr
    calc
      1 ≤ |(C.det : ℝ)| := one_le_abs_int_cast hn
      _ = w j * |(A.det : ℝ)| := by rw [habs, abs_of_pos hp, mul_comm]
      _ ≤ w j * cramerBound R M := mul_le_mul_of_nonneg_left hdA hp.le

/-- Independent columns in a finite matrix admit a nonsingular square row minor. -/
theorem exists_nonsingular_row_minor {m ι : Type*} [Finite m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) (hcols : LinearIndependent ℝ A.col) :
    ∃ r : ι → m, Function.Injective r ∧ (A.submatrix r id).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.row
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  have hrank : A.rank = Fintype.card ι := by
    have h : LinearIndependent ℝ A.transpose.row := hcols
    simpa using h.rank_matrix
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      finrank_span_range_row, hrank]
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hrows : LinearIndependent ℝ (A.submatrix (a ∘ e) id).row :=
    hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hrows)).ne_zero

/-- For independent integer columns, the weights are bounded using a square row minor. -/
theorem independent_weight_bounds {m ι : Type*} [Finite m] [Fintype ι]
    {R : ℕ} {M : ℝ} (hR : Fintype.card ι ≤ R) (hM : 1 ≤ M)
    (A : Matrix m ι ℤ) (b : m → ℤ) (w : ι → ℝ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ M) (hb : ∀ i, |(b i : ℝ)| ≤ M)
    (hcols : LinearIndependent ℝ (A.map (fun a : ℤ => (a : ℝ))).col)
    (hw : A.map (fun a : ℤ => (a : ℝ)) *ᵥ w = fun i => (b i : ℝ)) :
    ∀ j, |w j| ≤ cramerBound R M ∧ (0 < w j → 1 / cramerBound R M ≤ w j) := by
  classical
  obtain ⟨r, _, hdet⟩ := exists_nonsingular_row_minor _ hcols
  refine cramer_weight_bounds hR hM (A.submatrix r id) (b ∘ r) w
    (fun i j => hA (r i) j) (fun i => hb (r i)) ?_ ?_
  · intro hz
    apply hdet
    rw [submatrix_map, ← int_det_cast, hz, Int.cast_zero]
  · exact funext fun i => congrFun hw (r i)

end FiveMinus
