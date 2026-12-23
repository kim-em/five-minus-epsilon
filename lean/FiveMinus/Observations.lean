module

public import FiveMinus.Continuation
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Recover every formal coefficient using palettes of unbounded size. -/
noncomputable section
namespace FiveMinus
open Finset Polynomial
open scoped Classical
variable {k : ℕ}

theorem realise_kernel (p : Setoid (Fin k)) {q : ℕ} (hq : k ≤ q) :
    ∃ c : Fin k → Fin q, Setoid.ker c = p := by
  have bound : Fintype.card (Quotient p) ≤ Fintype.card (Fin q) :=
    (Fintype.card_quotient_le p).trans (by simpa)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le bound
  refine ⟨g ∘ Quotient.mk p, Setoid.ext fun x y => ?_⟩
  exact g.injective.eq_iff.trans ⟨Quotient.exact, Quotient.sound⟩

theorem zero_coefficients [Fintype (Setoid (Fin k))] (H : SimpleGraph (Fin k))
    (P : Setoid (Fin k) → Polynomial ℝ)
    (h : ∀ (q : ℕ), 0 < q → ∀ c : Fin k → Fin q, Respects H (Setoid.ker c) →
      ∑ p, (if p ≤ Setoid.ker c then (P p).eval (q : ℝ) else 0) = 0)
    (p : Setoid (Fin k)) (hp : Respects H p) : P p = 0 := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun m : ℕ => ((m + k + 1 : ℕ) : ℝ)) := by
      intro a b eq
      have : a + k + 1 = b + k + 1 := Nat.cast_injective eq
      omega
    apply Set.infinite_of_injective_forall_mem hi
    intro m
    let q := m + k + 1
    obtain ⟨c, hc⟩ := realise_kernel p (q := q) (by unfold q; omega)
    have eq := h q (Nat.succ_pos _) c (hc.symm ▸ hp)
    rw [hc, sum_eq_single p] at eq
    · change (P p).eval (q : ℝ) = (0 : Polynomial ℝ).eval _
      simpa using eq
    · intro t _ ne
      split
      next le =>
        have ht : Respects H t := fun i j e hij => hp i j e (le hij)
        rw [ih t (lt_of_le_of_ne le ne) ht, eval_zero]
      next => rfl
    · simp
end FiveMinus
