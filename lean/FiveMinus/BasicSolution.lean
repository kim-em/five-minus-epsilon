module

public import FiveMinus.Determinant
public import FiveMinus.Support

@[expose] public section

/-! Bounded nonnegative representations by independent integer columns. -/

namespace FiveMinus

open Matrix

/-- A nonnegative representation with a distinguished positive coefficient can be
reduced to at most `r` columns, with determinant bounds on the resulting weights. -/
theorem exists_bounded_solution {D I : Type*} [Fintype D] [Fintype I]
    {r : ℕ} {M : ℝ} (hd : Fintype.card D ≤ r) (hm : 1 ≤ M)
    (v : I → D → ℤ) (b : D → ℤ)
    (hv : ∀ i j, |(v i j : ℝ)| ≤ M) (hb : ∀ j, |(b j : ℝ)| ≤ M)
    (φ : (D → ℝ) →ₗ[ℝ] ℝ) (k : I) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : 0 < w k)
    (hφ : ∀ i, 0 ≤ φ (fun j => (v i j : ℝ)))
    (hφk : 0 < φ (fun j => (v k j : ℝ)))
    (eq : (∑ i, w i • (fun j => (v i j : ℝ))) = fun j => (b j : ℝ)) :
    ∃ (s : Finset I) (a : I → ℝ), k ∈ s ∧ s.card ≤ r ∧
      (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ cramerBound r M) ∧ 1 / cramerBound r M ≤ a k ∧
      (∑ i ∈ s, a i • (fun j => (v i j : ℝ))) = fun j => (b j : ℝ) := by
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
    rw [← s.sum_attach, Finset.attach_eq_univ] at hsol
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using congrFun hsol j
  have hbounds := independent_weight_bounds hc hm A b (fun i : s => a i)
    (fun j i => hv i j) hb hcols hmul
  refine ⟨s, a, hks, by simpa only [Fintype.card_coe] using hc, ?_, ?_, hsol⟩
  · intro i hi
    exact ⟨(ha i hi).le, (le_abs_self _).trans (hbounds ⟨i, hi⟩).1⟩
  · exact (hbounds ⟨k, hks⟩).2 (ha k hks)

end FiveMinus
