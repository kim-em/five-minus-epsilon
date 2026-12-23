module

public import FiveMinus.Flat

@[expose] public section

/-! Verification criterion in the coordinates used by the flat checker.
Indices are ordered so that all equalities imposed by i hold on j iff i ≤ j.
The zeta transform is injective even if a word uses more than five names. -/
noncomputable section
namespace FiveMinus
open Finset
open scoped Classical
variable {D I : Type*} [Fintype D] [PartialOrder D] [Fintype I]

def onPattern (v : D → ℝ) (j : D) :=
  ∑ i ∈ univ.filter (· ≤ j), v i

theorem onPattern_injective : Function.Injective (onPattern (D := D)) := by
  intro a b h
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let s := univ.filter (· ≤ j)
    have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    have hh : ∑ i ∈ s, a i = ∑ i ∈ s, b i := congrFun h j
    rw [← add_sum_erase s _ hj, ← add_sum_erase s b hj] at hh
    have lt : ∑ i ∈ s.erase j, a i = ∑ i ∈ s.erase j, b i := by
      apply sum_congr rfl
      intro i hi
      exact ih i (lt_of_le_of_ne (mem_filter.mp (mem_of_mem_erase hi)).2 (ne_of_mem_erase hi))
    rw [lt] at hh
    exact add_right_cancel hh

def patternMap (j : D) : (D → ℝ) →ₗ[ℝ] ℝ where
  toFun v := onPattern v j
  map_add' a b := by simp [onPattern, Finset.sum_add_distrib]
  map_smul' c a := by simp [onPattern, Finset.mul_sum]

/-- A certificate can be checked row by row, with integer numerators.
In particular the verifier need not implement exact rational LP. -/
theorem reserve_of_pattern_rows [DecidableEq D]
    (v : I → D → ℝ) (t : D → ℝ) (k : D) (w : I → ℤ) (r : D → ℤ)
    {scale : ℤ} (hs : 0 < scale) (hw : ∀ i, 0 ≤ w i)
    (rows : ∀ j, (scale : ℝ) * onPattern t j =
      (∑ i, (w i : ℝ) * onPattern (v i) j) +
        ∑ i ∈ univ.filter (· ≤ j), (r i : ℝ))
    (balance : 0 < r k - ∑ i ∈ univ.erase k, max 0 (-r i))
    {K : PointedCone ℝ (D → ℝ)}
    (tests : ∀ i, v i ∈ K)
    (indicators : ∀ i, Pi.single i (1 : ℝ) ∈ K)
    (complements : ∀ i, Pi.single k (1 : ℝ) - Pi.single i (1 : ℝ) ∈ K) :
    HasReserve K (Pi.single k (1 : ℝ)) t := by
  have hpos : 0 < (scale : ℝ) := by exact_mod_cast hs
  let a := ∑ i, ((w i : ℝ) / scale) • v i
  have ha : a ∈ K := by
    apply K.sum_mem
    intro i _
    exact K.smul_mem (r := (w i : ℝ) / scale) (div_nonneg (by exact_mod_cast hw i) hpos.le)
      (tests i)
  refine hasReserve_of_signed_residual k (c := fun i => (r i : ℝ) / scale) ha ?_ indicators complements
    (signed_residual_balance_of_integer k r hs balance)
  apply onPattern_injective
  funext j
  change onPattern t j = patternMap j (a + _)
  unfold a
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  change onPattern t j = (∑ i, (w i : ℝ) * onPattern (v i) j) * (scale : ℝ)⁻¹ +
    ∑ i ∈ univ.filter (· ≤ j), (r i : ℝ) * (scale : ℝ)⁻¹
  rw [← Finset.sum_mul, ← add_mul, ← div_eq_mul_inv, eq_div_iff hpos.ne', mul_comm, rows]

end FiveMinus
