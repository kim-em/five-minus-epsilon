module

public import FiveMinus.Cone
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Absorb the signed residual of a flat certificate using complements of the equality
indicators. The weighted sum of the certificate columns is already in the test cone. -/

namespace FiveMinus

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The empty coefficient pays for the negative part of every other coefficient. A strictly
positive balance gives a reserve. -/
theorem hasReserve_of_signed_residual {K : PointedCone ℝ (ι → ℝ)} (k : ι)
    {target weighted c : ι → ℝ} (hweighted : weighted ∈ K) (hresidual : target = weighted + c)
    (hind : ∀ i, Pi.single i (1 : ℝ) ∈ K)
    (hcompl : ∀ i, Pi.single k (1 : ℝ) - Pi.single i (1 : ℝ) ∈ K)
    (hbalance : 0 < c k - ∑ i ∈ Finset.univ.erase k, max 0 (-c i)) :
    HasReserve K (Pi.single k (1 : ℝ)) target := by
  let E (i : ι) : ι → ℝ := Pi.single i 1
  let s := Finset.univ.erase k
  let neg (i : ι) := max 0 (-c i)
  let r := c k - ∑ i ∈ s, neg i
  have hterm (i : ι) : c i • E i + neg i • E k ∈ K := by
    have hsplit : max 0 (c i) - neg i = c i := by
      dsimp [neg]
      rcases le_total 0 (c i) with hi | hi
      · rw [max_eq_right hi, max_eq_left (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_left hi, max_eq_right (neg_nonneg.mpr hi), zero_sub, neg_neg]
    have heq : max 0 (c i) • E i + neg i • (E k - E i) = c i • E i + neg i • E k := by
      rw [smul_sub]
      calc
        _ = (max 0 (c i) • E i - neg i • E i) + neg i • E k := by abel
        _ = _ := by rw [← sub_smul, hsplit]
    rw [← heq]
    exact K.add_mem (PointedCone.smul_mem K (le_max_left _ _) (hind i))
      (PointedCone.smul_mem K (le_max_left _ _) (hcompl i))
  have hrest : (∑ i ∈ s, c i • E i) + (∑ i ∈ s, neg i) • E k ∈ K := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Submodule.sum_mem K fun i _ => hterm i
  have hdecomp : c = c k • E k + ∑ i ∈ s, c i • E i := by
    rw [Finset.add_sum_erase Finset.univ (fun i => c i • E i) (Finset.mem_univ k)]
    ext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp [E]
    · intro i hij
      simp [E, Pi.single_eq_of_ne hij.symm]
  refine ⟨r, hbalance, ?_⟩
  change target - r • E k ∈ K
  have heq : target - r • E k =
      weighted + ((∑ i ∈ s, c i • E i) + (∑ i ∈ s, neg i) • E k) := by
    calc
      _ = weighted + c - r • E k := by rw [hresidual]
      _ = weighted + (c k • E k + ∑ i ∈ s, c i • E i) - r • E k :=
        congrArg (fun x => weighted + x - r • E k) hdecomp
      _ = _ := by dsimp [r]; rw [sub_smul]; abel
  rw [heq]
  exact K.add_mem hweighted hrest

/-- An integer certificate balance stays positive after division by a common positive scale. -/
theorem signed_residual_balance_of_integer (k : ι) (n : ι → ℤ) {scale : ℤ}
    (hscale : 0 < scale) (hbalance : 0 < n k - ∑ i ∈ Finset.univ.erase k, max 0 (-n i)) :
    0 < (n k : ℝ) / (scale : ℝ) -
      ∑ i ∈ Finset.univ.erase k, max 0 (-((n i : ℝ) / (scale : ℝ))) := by
  have hscale' : 0 < (scale : ℝ) := by exact_mod_cast hscale
  have hneg (i : ι) : max 0 (-((n i : ℝ) / (scale : ℝ))) =
      ((max 0 (-n i) : ℤ) : ℝ) / (scale : ℝ) := by
    rw [Int.cast_max, Int.cast_zero, Int.cast_neg, ← max_div_div_right hscale'.le, zero_div, neg_div]
  simp_rw [hneg, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← sub_mul, ← Int.cast_sum, ← Int.cast_sub]
  exact mul_pos (by exact_mod_cast hbalance) (inv_pos.mpr hscale')

end FiveMinus
