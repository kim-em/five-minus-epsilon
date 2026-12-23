module

public import FiveMinus.Determinant
public import FiveMinus.Support
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! Integer Cramer bounds with a distinguished column of one-norm at most one. -/
noncomputable section
namespace FiveMinus

open Matrix Finset

/-- Leibniz's formula sums over a subset of all functions choosing one row per
column. Summing over all such functions gives the product of the column one-norms. -/
theorem det_le_column_norms {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    |A.det| ≤ ∏ j, ∑ i, |A i j| := by
  classical
  rw [det_apply']
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul, abs_unit_intCast, one_mul, abs_prod]
  rw [Fintype.prod_sum]
  let f (r : I → I) := ∏ j : I, |A (r j) j|
  change (∑ σ : Equiv.Perm I, f σ) ≤ ∑ r : I → I, f r
  rw [← sum_image (g := fun σ : Equiv.Perm I => (σ : I → I))
    Equiv.coe_fn_injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intro r _ _; positivity)

private theorem det_le_unit_column {I : Type*} [Fintype I] [DecidableEq I]
    {R : ℕ} {M : ℝ} (hR : Fintype.card I ≤ R) (hM : 1 ≤ M)
    (A : Matrix I I ℝ) (k : I)
    (hk : (∑ i, |A i k|) ≤ 1) (hA : ∀ j ≠ k, (∑ i, |A i j|) ≤ M) :
    |A.det| ≤ M ^ (R - 1) := by
  refine (det_le_column_norms A).trans ?_
  rw [← prod_erase_mul _ _ (mem_univ k)]
  calc
    _ ≤ (∏ _ ∈ (univ : Finset I).erase k, M) * 1 := by
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => abs_nonneg _))
          (fun j hj => hA j (ne_of_mem_erase hj))) hk
        (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    _ = M ^ (Fintype.card I - 1) := by simp
    _ ≤ _ := pow_le_pow_right₀ hM (by omega)

private theorem sum_abs_submatrix_le {D I : Type*} [Fintype D] [Fintype I]
    (r : I → D) (hr : Function.Injective r) (v : D → ℤ) :
    (∑ i, |(v (r i) : ℝ)|) ≤ ∑ j, |(v j : ℝ)| := by
  classical
  rw [← sum_image (f := fun j => |(v j : ℝ)|) (g := r) hr.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

private theorem cast_int_det {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) :
    (A.det : ℝ) = (A.map (fun a => (a : ℝ))).det :=
  (Int.castRingHom ℝ).map_det A

/-- The denominator and the nonempty numerators retain the distinguished unit
column. The empty numerator is used only through strict integer positivity. -/
theorem independent_integer_weights {D I : Type*} [Fintype D] [Fintype I]
    {R : ℕ} {M : ℝ} (hR : Fintype.card I ≤ R) (hM : 1 ≤ M)
    (A : Matrix D I ℤ) (b : D → ℤ) (w : I → ℝ) (k : I)
    (hk : (∑ i, |(A i k : ℝ)|) ≤ 1) (hA : ∀ j, (∑ i, |(A i j : ℝ)|) ≤ M)
    (hb : (∑ i, |(b i : ℝ)|) ≤ M) (hw : ∀ j, 0 < w j)
    (hcols : LinearIndependent ℝ (A.map (fun a => (a : ℝ))).col)
    (hmul : A.map (fun a => (a : ℝ)) *ᵥ w = fun i => (b i : ℝ)) :
    ∃ (q : ℕ) (a : I → ℕ), 0 < q ∧ (q : ℝ) ≤ M ^ (R - 1) ∧
      (∀ j, 0 < a j) ∧ (∀ j ≠ k, (a j : ℝ) ≤ M ^ (R - 1)) ∧
      ∀ j, (a j : ℝ) = q * w j := by
  classical
  obtain ⟨r, hr, hdet⟩ := exists_nonsingular_row_minor _ hcols
  let S : Matrix I I ℤ := A.submatrix r id
  let S' : Matrix I I ℝ := S.map Int.cast
  let b' := b ∘ r
  have hsdet : S.det ≠ 0 := by
    intro hz
    apply hdet
    change S'.det = 0
    rw [← cast_int_det S, hz, Int.cast_zero]
  have hs : S' *ᵥ w = fun i => (b' i : ℝ) := funext fun i => congrFun hmul (r i)
  have hk' : (∑ i, |S' i k|) ≤ 1 :=
    (sum_abs_submatrix_le r hr (fun i => A i k)).trans hk
  have hA' : ∀ j, (∑ i, |S' i j|) ≤ M :=
    fun j => (sum_abs_submatrix_le r hr (fun i => A i j)).trans (hA j)
  have hb' : (∑ i, |(b' i : ℝ)|) ≤ M := (sum_abs_submatrix_le r hr b).trans hb
  let q := S.det.natAbs
  let a (j : I) := (S.updateCol j b').det.natAbs
  have abs_cast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hq : 0 < q := Int.natAbs_pos.mpr hsdet
  have ha (j : I) : (a j : ℝ) = q * w j := by
    have hcramer : S'.cramer (fun i => (b' i : ℝ)) = S'.det • w := by
      rw [cramer_eq_adjugate_mulVec, ← hs, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec]
    have hj := congrFun hcramer j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at hj
    change ((S.updateCol j b').det.natAbs : ℝ) = (S.det.natAbs : ℝ) * w j
    rw [abs_cast, abs_cast, cast_int_det, cast_int_det, map_updateCol]
    change |(S'.updateCol j fun i => (b' i : ℝ)).det| = _
    rw [hj, abs_mul, abs_of_pos (hw j)]
  refine ⟨q, a, hq, ?_, ?_, ?_, ha⟩
  · change (S.det.natAbs : ℝ) ≤ _
    rw [abs_cast, cast_int_det]
    exact det_le_unit_column hR hM S' k hk' (fun j _ => hA' j)
  · intro j
    have : (0 : ℝ) < a j := by rw [ha]; exact mul_pos (by exact_mod_cast hq) (hw j)
    exact_mod_cast this
  · intro j hj
    change ((S.updateCol j b').det.natAbs : ℝ) ≤ _
    rw [abs_cast, cast_int_det, map_updateCol]
    change |(S'.updateCol j fun i => (b' i : ℝ)).det| ≤ _
    apply det_le_unit_column hR hM _ k
    · simpa [updateCol_apply, Ne.symm hj] using hk'
    · intro l _
      by_cases hl : l = j
      · simpa [updateCol_apply, hl] using hb'
      · simpa [updateCol_apply, hl] using hA' l

/-- Find an independent positive support and clear the determinant of its
nonsingular minor, keeping the empty coefficient positive. -/
theorem exists_integer_solution {D I : Type*} [Fintype D] [Fintype I]
    {r : ℕ} {M : ℝ} (hd : Fintype.card D ≤ r) (hm : 1 ≤ M)
    (v : I → D → ℤ) (b : D → ℤ) (k : I)
    (hunit : (∑ j, |(v k j : ℝ)|) ≤ 1)
    (hv : ∀ i, (∑ j, |(v i j : ℝ)|) ≤ M) (hb : (∑ j, |(b j : ℝ)|) ≤ M)
    (φ : (D → ℝ) →ₗ[ℝ] ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : 0 < w k)
    (hφ : ∀ i, 0 ≤ φ (fun j => (v i j : ℝ)))
    (hφk : 0 < φ (fun j => (v k j : ℝ)))
    (eq : (∑ i, w i • (fun j => (v i j : ℝ))) = fun j => (b j : ℝ)) :
    ∃ (s : Finset I) (q : ℕ) (a : I → ℕ), k ∈ s ∧ s.card ≤ r ∧
      0 < q ∧ (q : ℝ) ≤ M ^ (r - 1) ∧ (∀ i ∈ s, 0 < a i) ∧
      (∀ i ∈ s, i ≠ k → (a i : ℝ) ≤ M ^ (r - 1)) ∧
      (∑ i ∈ s, (a i : ℝ) • (fun j => (v i j : ℝ))) = (q : ℝ) • fun j => (b j : ℝ) := by
  classical
  obtain ⟨s, a, hks, ha, hsum, hli⟩ :=
    exists_independent_support (fun i j => (v i j : ℝ)) φ k w hw hk hφ hφk
  let A : Matrix D s ℤ := fun j i => v i j
  have hcols : LinearIndependent ℝ (A.map (fun n => (n : ℝ))).col := hli
  have hc : Fintype.card s ≤ r := calc
    _ ≤ Module.finrank ℝ (D → ℝ) := hcols.fintype_card_le_finrank
    _ = Fintype.card D := Module.finrank_fintype_fun_eq_card ℝ
    _ ≤ r := hd
  have hsol : (∑ i ∈ s, a i • (fun j => (v i j : ℝ))) = fun j => (b j : ℝ) := hsum.trans eq
  have hmul : A.map (fun n => (n : ℝ)) *ᵥ (fun i : s => a i) = fun j => (b j : ℝ) := by
    funext j
    change (∑ i : s, (v i j : ℝ) * a i) = (b j : ℝ)
    rw [← s.sum_attach, attach_eq_univ] at hsol
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hsol j
  obtain ⟨q, c, hq, hqM, hc0, hcM, hca⟩ :=
    independent_integer_weights hc hm A b (fun i : s => a i) ⟨k, hks⟩
      hunit (fun i => hv i) hb (fun i => ha i i.property) hcols hmul
  let d (i : I) := if hi : i ∈ s then c ⟨i, hi⟩ else 0
  refine ⟨s, q, d, hks, by simpa only [Fintype.card_coe] using hc, hq, hqM, ?_, ?_, ?_⟩
  · intro i hi
    simpa [d, hi] using hc0 ⟨i, hi⟩
  · intro i hi hik
    simpa [d, hi] using hcM ⟨i, hi⟩ (by simpa using hik)
  · rw [← hsol, smul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show d i = c ⟨i, hi⟩ by simp [d, hi], hca, mul_smul]

end FiveMinus
