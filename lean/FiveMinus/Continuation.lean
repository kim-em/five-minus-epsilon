module

public import FiveMinus.Rim
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Polynomial continuation of glued counts from natural palettes. -/
noncomputable section
namespace FiveMinus
open Polynomial Finset
open scoped Classical
universe u
variable {W : Type*} {n l : ℕ} {a b : ℝ → ℝ}

def PolynomialFn (a : ℝ → ℝ) := ∃ p : ℝ[X], ∀ x, p.eval x = a x

theorem PolynomialFn.ext (ha : PolynomialFn a) (hb : PolynomialFn b)
    (h : ∀ q : ℕ, a q = b q) : a = b := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have eq := Polynomial.eq_of_infinite_eval_eq p q
    (Set.infinite_of_injective_forall_mem Nat.cast_injective (by
      intro m
      change p.eval (m : ℝ) = q.eval (m : ℝ)
      rw [hp, hq, h]))
  funext x
  rw [← hp, ← hq, eq]

theorem PolynomialFn.add (ha : PolynomialFn a) (hb : PolynomialFn b) :
    PolynomialFn (fun x => a x + b x) := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  exact ⟨p + q, by simp [hp, hq]⟩

theorem PolynomialFn.scalePow (ha : PolynomialFn a) (r : ℝ) (k : ℕ) :
    PolynomialFn (fun x => r * a x * x ^ k) := by
  obtain ⟨p, hp⟩ := ha
  exact ⟨C r * p * X ^ k, by simp [hp]⟩

theorem PolynomialFn.sum {I : Type*} [Fintype I] {f : I → ℝ → ℝ}
    (h : ∀ i, PolynomialFn (f i)) : PolynomialFn (fun x => ∑ i, f i x) := by
  choose p hp using h
  exact ⟨∑ i, p i, fun x => by rw [eval_finsetSum]; simp [hp]⟩

theorem polynomial_chrom (G : SimpleGraph W) [Fintype G.edgeSet] : PolynomialFn (chrom G) :=
  ⟨G.chromaticPolynomial.map (Int.castRingHom ℝ), fun x => by rw [eval_map]; rfl⟩

theorem SumBelow.poly (h : SumBelow.{u} n a) : PolynomialFn a := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | graph G _ _ => exact polynomial_chrom G
  | add _ _ ha hb => exact ha.add hb
  | scale _ _ ha => simpa using ha.scalePow _ 0

theorem Word.poly {D : Type} (w : Word D l) (e : Exterior.{u} D n a) :
    PolynomialFn (fun x => (w.glued e).value x x) :=
  PolynomialFn.sum (f := fun i x => (w.sign i : ℝ) *
    e.eval x (Pi.single (w.index i) 1) * x ^ w.degree i)
    (fun i => (e.forest (w.index i)).poly.scalePow _ _)

theorem chrom_nat [Finite W] (G : SimpleGraph W) [Fintype G.edgeSet] (q : ℕ) :
    chrom G q = Nat.card (G.Coloring (Fin q)) := by
  have eq := eval₂_at_apply (p := G.chromaticPolynomial) (Int.castRingHom ℝ) (q : ℤ)
  rw [SimpleGraph.eval_chromaticPolynomial] at eq
  simp only [map_natCast] at eq
  exact eq

end FiveMinus
