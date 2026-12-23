module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

/-! Reduction of the support of a nonnegative linear combination. -/

namespace FiveMinus

open Finset

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A nontrivial relation can be oriented so that subtracting it preserves the
coefficient at `k` and decreases some other coefficient. -/
private theorem exists_support_direction
    (v : ι → V) (φ : V →ₗ[ℝ] ℝ) {s : Finset ι} {k : ι} (hk : k ∈ s)
    (hφ : ∀ i, 0 ≤ φ (v i)) (hφk : 0 < φ (v k))
    (h : ¬ LinearIndepOn ℝ v (s : Set ι)) :
    ∃ d : ι → ℝ, (∑ i ∈ s, d i • v i) = 0 ∧ d k ≤ 0 ∧ ∃ i ∈ s, 0 < d i := by
  obtain ⟨c, hc, hcn⟩ := not_linearIndepOn_finset_iff.mp h
  have neg_relation (d : ι → ℝ) (hd : (∑ i ∈ s, d i • v i) = 0) :
      (∑ i ∈ s, (-d i) • v i) = 0 := by
    simp only [neg_smul, sum_neg_distrib, hd, neg_zero]
  obtain ⟨d, hd, hdk, i, hi, hdi⟩ :
      ∃ d : ι → ℝ, (∑ i ∈ s, d i • v i) = 0 ∧ d k ≤ 0 ∧ ∃ i ∈ s, d i ≠ 0 := by
    by_cases hck : c k ≤ 0
    · exact ⟨c, hc, hck, hcn⟩
    · obtain ⟨i, hi, hci⟩ := hcn
      exact ⟨fun j => -c j, neg_relation c hc, neg_nonpos.mpr (le_of_not_ge hck),
        i, hi, neg_ne_zero.mpr hci⟩
  by_cases hp : ∃ j ∈ s, 0 < d j
  · exact ⟨d, hd, hdk, hp⟩
  have hn (j : ι) (hj : j ∈ s) : d j ≤ 0 := le_of_not_gt (fun h => hp ⟨j, hj, h⟩)
  have hz : d k = 0 := by
    have hsum : (∑ j ∈ s, (-d j) * φ (v j)) = 0 := by
      simpa [map_sum, smul_eq_mul] using congrArg φ (neg_relation d hd)
    have hk_le : (-d k) * φ (v k) ≤ 0 := by
      rw [← hsum]
      exact single_le_sum (fun j hj => mul_nonneg (neg_nonneg.mpr (hn j hj)) (hφ j)) hk
    by_contra hne
    exact (not_lt_of_ge hk_le) (mul_pos (neg_pos.mpr (lt_of_le_of_ne hdk hne)) hφk)
  exact ⟨fun j => -d j, neg_relation d hd, by simp [hz], i, hi,
    neg_pos.mpr (lt_of_le_of_ne (hn i hi) hdi)⟩

/-- A positive coefficient on a column detected by a nonnegative linear
functional can be retained when reducing the support to independent columns. -/
theorem exists_independent_support [Fintype ι]
    (v : ι → V) (φ : V →ₗ[ℝ] ℝ) (k : ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : 0 < w k)
    (hφ : ∀ i, 0 ≤ φ (v i)) (hφk : 0 < φ (v k)) :
    ∃ (s : Finset ι) (a : ι → ℝ), k ∈ s ∧ (∀ i ∈ s, 0 < a i) ∧
      (∑ i ∈ s, a i • v i) = (∑ i, w i • v i) ∧ LinearIndepOn ℝ v (s : Set ι) := by
  classical
  suffices reduce : ∀ (s : Finset ι) (a : ι → ℝ), k ∈ s → (∀ i ∈ s, 0 < a i) →
      (∑ i ∈ s, a i • v i) = (∑ i, w i • v i) →
      ∃ (t : Finset ι) (b : ι → ℝ), k ∈ t ∧ (∀ i ∈ t, 0 < b i) ∧
        (∑ i ∈ t, b i • v i) = (∑ i, w i • v i) ∧ LinearIndepOn ℝ v (t : Set ι) by
    let s := univ.filter (fun i => 0 < w i)
    refine reduce s w (by simp [s, hk]) (fun i hi => (mem_filter.mp hi).2) ?_
    refine sum_subset (filter_subset _ _) ?_
    intro i _ hi
    have hi0 : w i = 0 := le_antisymm (by simpa [s] using hi) (hw i)
    simp [hi0]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a hks ha ha_sum
    by_cases h : LinearIndepOn ℝ v (s : Set ι)
    · exact ⟨s, a, hks, ha, ha_sum, h⟩
    obtain ⟨d, hd, hdk, j, hjs, hj⟩ := exists_support_direction v φ hks hφ hφk h
    let shrinking := s.filter (fun i => 0 < d i)
    obtain ⟨i₀, hi₀, hmin⟩ := shrinking.exists_min_image (fun i => a i / d i)
      ⟨j, mem_filter.mpr ⟨hjs, hj⟩⟩
    have hi₀s := (mem_filter.mp hi₀).1
    have hi₀d := (mem_filter.mp hi₀).2
    let step := a i₀ / d i₀
    have hstep : 0 ≤ step := div_nonneg (ha i₀ hi₀s).le hi₀d.le
    let b : ι → ℝ := fun i => a i - step * d i
    have hb (i : ι) (hi : i ∈ s) : 0 ≤ b i := by
      apply sub_nonneg.mpr
      by_cases hid : 0 < d i
      · exact (le_div_iff₀ hid).mp (hmin i (mem_filter.mpr ⟨hi, hid⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hstep (le_of_not_gt hid)).trans (ha i hi).le
    have hi₀b : b i₀ = 0 := by simp [b, step, hi₀d.ne']
    let t := s.filter (fun i => 0 < b i)
    have ht : t ⊂ s := by
      refine (filter_subset _ _).ssubset_of_ne ?_
      intro heq
      have hi : i₀ ∈ t := by
        rw [show t = s from heq]
        exact hi₀s
      exact (lt_irrefl (0 : ℝ)) (hi₀b ▸ (mem_filter.mp hi).2)
    have hkt : k ∈ t := mem_filter.mpr ⟨hks,
      sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hstep hdk).trans_lt (ha k hks))⟩
    refine ih t ht b hkt (fun i hi => (mem_filter.mp hi).2) ?_
    calc
      ∑ i ∈ t, b i • v i = ∑ i ∈ s, b i • v i := by
        refine sum_subset (filter_subset _ _) ?_
        intro i hi hit
        have hi0 : b i = 0 := le_antisymm (by simpa [t, hi] using hit) (hb i hi)
        simp [hi0]
      _ = ∑ i ∈ s, a i • v i := by
        simp only [b, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hd, smul_zero, sub_zero]
      _ = ∑ i, w i • v i := ha_sum

end FiveMinus
