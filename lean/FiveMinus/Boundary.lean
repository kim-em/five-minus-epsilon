module

public import FiveMinus.Reduction
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! Signed component expansions in a formal boundary basis. -/
noncomputable section
namespace FiveMinus
open Finset
open scoped Classical
universe u

structure Word (D : Type) (l : ℕ) where
  count : ℕ
  size : count ≤ 2 ^ (3 * l)
  index : Fin count → D
  negative : Fin count → Bool
  degree : Fin count → ℕ
  bound : ∀ i, degree i ≤ l

variable {D : Type} {l n : ℕ} {E : ℝ → ℝ}

structure Exterior (D : Type) (n : ℕ) (E : ℝ → ℝ) where
  eval : ℝ → (D → ℝ) →ₗ[ℝ] ℝ
  forest : ∀ j, SumBelow.{u} n (fun x => eval x (Pi.single j 1))
  complement : ∀ j, SumBelow.{u} n (fun x => E x - eval x (Pi.single j 1))

namespace Word
variable (p : Word D l)

def sign (i : Fin p.count) : ℤ := if p.negative i then -1 else 1

def column (j : D) : ℤ :=
  ∑ i, if p.index i = j then p.sign i * 5 ^ p.degree i else 0

def vector : D → ℝ := fun j => (p.column j : ℝ)

theorem column_le (j : D) : |(p.column j : ℝ)| ≤ mass l := by
  unfold column
  push_cast
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin p.count, (6 : ℝ) ^ l := by
      apply sum_le_sum
      intro i _
      have h : (5 : ℝ) ^ p.degree i ≤ 6 ^ l :=
        (pow_le_pow_left₀ (by norm_num) (show (5 : ℝ) ≤ 6 by norm_num) _).trans
          (pow_le_pow_right₀ (by norm_num) (p.bound i))
      by_cases he : p.index i = j
      · cases hn : p.negative i <;> simpa [he, abs_mul, sign, abs_pow, hn] using h
      · simp [he]
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : (p.count : ℝ) ≤ 2 ^ (3 * l) := by exact_mod_cast p.size
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
        (mass_bound (n := l) (m := 3 * l) le_rfl le_rfl)

theorem vector_eq : p.vector =
    ∑ i, ((p.sign i : ℝ) * 5 ^ p.degree i) • (Pi.single (p.index i) 1 : D → ℝ) := by
  ext j
  simp only [vector, column, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : p.index i = j
  · simp [h]
  · simp [h]

variable (e : Exterior.{u} D n E)

private theorem plus (j : D) :
    SumBelow.{u} n (fun x => E x + e.eval x (Pi.single j 1)) := by
  have h := (e.complement j).add ((e.forest j).add (e.forest j))
  convert h using 1
  ext; ring

def glued : Glued.{u} n l E where
  count := p.count
  size := p.size
  degree := p.degree
  bound := p.bound
  coeff i x := (p.sign i : ℝ) * e.eval x (Pi.single (p.index i) 1)
  lower i := by
    cases h : p.negative i
    · simpa [sign, h] using plus e (p.index i)
    · simpa [sign, h, sub_eq_add_neg] using e.complement (p.index i)
  upper i := by
    cases h : p.negative i
    · simpa [sign, h] using e.complement (p.index i)
    · simpa [sign, h] using plus e (p.index i)

theorem value_five (x : ℝ) : (p.glued e).value x 5 = e.eval x p.vector := by
  rw [p.vector_eq, map_sum]
  unfold Glued.value
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  dsimp [glued]
  ring

end Word
end FiveMinus
