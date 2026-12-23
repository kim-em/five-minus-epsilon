module

public import FiveMinus.Planar

@[expose] public section

/-! Glued graph expansions and the induction hypothesis.
Every exterior function used here is a function of a real argument.
The identity at five must hold for every exterior parameter. -/
noncomputable section
namespace FiveMinus
open scoped Classical
universe u

/-- The zero case includes a contracted loop. -/
inductive SumBelow (n : ℕ) : (ℝ → ℝ) → Prop
  | zero : SumBelow n (fun _ => 0)
  | graph {W : Type u} [Fintype W] (G : SimpleGraph W)
      (lt : Fintype.card W < n) (hp : SimpleGraph.IsPlanar G) : SumBelow n (chrom G)
  | add {a b} : SumBelow n a → SumBelow n b → SumBelow n (fun x => a x + b x)
  | scale {a} {c : ℝ} : 0 ≤ c → SumBelow n a → SumBelow n (fun x => c * a x)

theorem SumBelow.nonneg {n : ℕ} {x : ℝ} {a : ℝ → ℝ}
    (h : SumBelow.{u} n a) (ih : Below.{u} n x) : 0 ≤ a x := by
  induction h with
  | zero => exact le_rfl
  | graph G lt hp => exact (ih G lt hp).le
  | add _ _ ha hb => exact add_nonneg ha hb
  | scale hc _ ha => exact mul_nonneg hc ha

/-- A signed Whitney expansion with exterior evaluation E.
For each equality forest its exterior value and its complement are
sums of smaller graph evaluations. -/
structure Glued (n L : ℕ) (E : ℝ → ℝ) where
  count : ℕ
  size : count ≤ 2 ^ (3 * L)
  coeff : Fin count → ℝ → ℝ
  lower : ∀ i, SumBelow.{u} n (fun x => E x + coeff i x)
  upper : ∀ i, SumBelow.{u} n (fun x => E x - coeff i x)
  degree : Fin count → ℕ
  bound : ∀ i, degree i ≤ L

def Glued.value {n L : ℕ} {E : ℝ → ℝ} (p : Glued n L E) (x y : ℝ) :=
  ∑ i, p.coeff i x * y ^ p.degree i

def Glued.expand {n L : ℕ} {E : ℝ → ℝ} (p : Glued.{u} n L E) {x : ℝ}
    (ih : Below.{u} n x) : Expansion L (E x) (p.value x) where
  n := p.count
  size := p.size
  a i := p.coeff i x
  d := p.degree
  degree := p.bound
  coeff i := by
    have h : 0 ≤ E x + p.coeff i x := (p.lower i).nonneg ih
    have k : 0 ≤ E x - p.coeff i x := (p.upper i).nonneg ih
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  eval _ := rfl

variable {V : Type u} [Fintype V]

structure Reduction (G : SimpleGraph V) (L R : ℕ) (B : ℝ) where
  W : Type u
  [fin : Fintype W]
  exterior : SimpleGraph W
  planar : SimpleGraph.IsPlanar exterior
  smaller : Fintype.card W < Fintype.card V
  patch : Glued.{u} (Fintype.card V) L (chrom exterior)
  glue : ∀ x, patch.value x x = chrom G x
  I : Type
  [finiteTests : Fintype I]
  size : Fintype.card I ≤ R
  tests : I → Glued.{u} (Fintype.card V) L (chrom exterior)
  reduce : ∀ i, SumBelow.{u} (Fintype.card V) (fun x => (tests i).value x x)
  weights : I → ℝ
  bounded : ∀ i, 0 ≤ weights i ∧ weights i ≤ B
  empty : ℝ
  reserve : 1 / B ≤ empty
  identity : ∀ x, patch.value x 5 =
    empty * chrom exterior x + ∑ i, weights i * (tests i).value x 5

attribute [instance] Reduction.fin Reduction.finiteTests

theorem Reduction.pos {G : SimpleGraph V} {L R : ℕ} {B x : ℝ}
    (p : Reduction G L R B) (ih : Below.{u} (Fintype.card V) x)
    (hB : 1 ≤ B) (hx : 5 - width L R B ≤ x) (h5 : x ≤ 5) :
    0 < chrom G x := by
  have hs := ih p.exterior p.smaller p.planar
  rw [← p.glue x]
  have hb : 0 < B := by linarith
  refine lt_of_lt_of_le (show 0 < chrom p.exterior x / (2 * B) by positivity)
    (transfer p.size hB hs hx h5 (p.patch.expand ih) (fun i => (p.tests i).value x)
      (fun i => (p.tests i).expand ih) p.weights p.bounded ?_ fun i => (p.reduce i).nonneg ih)
  rw [p.identity]
  have h := mul_le_mul_of_nonneg_right p.reserve hs.le
  rw [one_div, inv_mul_eq_div] at h
  exact add_le_add h le_rfl

end FiveMinus
