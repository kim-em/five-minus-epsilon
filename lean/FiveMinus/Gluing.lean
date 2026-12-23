module

public import FiveMinus.Continuation

@[expose] public section

/-! Gluing at a common boundary. A colouring of the glued graph is an
exterior colouring together with an extension of its boundary colours. -/
noncomputable section
namespace FiveMinus
open Finset SimpleGraph
open scoped Classical
universe u
variable {k n l : ℕ} {H : SimpleGraph (Fin k)} {W : Type u} [Fintype W]
  {V Y : Type*}

structure Outside (H : SimpleGraph (Fin k)) (W : Type u) where
  G : SimpleGraph W
  b : Fin k → W
  proper : ∀ ⦃i j⦄, H.Adj i j → G.Adj (b i) (b j)

namespace Outside
variable (o : Outside H W)

def boundary {q : ℕ} (f : o.G.Coloring (Fin q)) (i : Fin k) := f (o.b i)

omit [Fintype W] in
theorem respects {q : ℕ} (f : o.G.Coloring (Fin q)) :
    Respects H (Setoid.ker (o.boundary f)) :=
  fun _ _ h => f.valid (o.proper h)

def Coupled (p : Filling (Fin k) V) (q : ℕ) :=
  Σ f : o.G.Coloring (Fin q), {g : V → Fin q // p.Allows (o.boundary f) g}

theorem coupled_count [Finite V] (p : Filling (Fin k) V) (q : ℕ) :
    Nat.card (o.Coupled p q) = ∑ f : o.G.Coloring (Fin q), p.count (o.boundary f) :=
  Nat.card_sigma

structure Forests (n : ℕ) where
  term : RimIndex H → ℝ → ℝ
  lower : ∀ i, SumBelow.{u} n (term i)
  upper : ∀ i, SumBelow.{u} n (fun x => chrom o.G x - term i x)
  counts : ∀ i (q : ℕ), term i q =
    ∑ f : o.G.Coloring (Fin q), if i.agrees (o.boundary f) then (1 : ℝ) else 0

namespace Forests
variable {o} (A : o.Forests n)

def lin (x : ℝ) : (RimIndex H → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, A.term i x • LinearMap.proj i

theorem lin_single (x : ℝ) (i : RimIndex H) [DecidableEq (RimIndex H)] :
    A.lin x (Pi.single i 1) = A.term i x := by
  rw [lin, LinearMap.sum_apply, sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

def exterior : Exterior.{u} (RimIndex H) n (chrom o.G) where
  eval := A.lin
  forest i := by simp_rw [lin_single]; exact A.lower i
  complement i := by simp_rw [lin_single]; exact A.upper i

theorem value_nat (w : Word (RimIndex H) l) (q : ℕ) :
    (w.glued A.exterior).value q q =
      ∑ f : o.G.Coloring (Fin q), w.atRim (o.boundary f) q := by
  unfold Glued.value Word.atRim
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Word.glued, exterior]
  rw [lin_single, A.counts, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun f _ => ?_
  split <;> simp

variable [Finite V] (p : Filling (Fin k) V) (h : p.NoCrossing) (sz : p.Fits l)
include h sz

theorem count_nat (q : ℕ) :
    ((p.word H h sz).glued A.exterior).value q q = Nat.card (o.Coupled p q) := by
  rw [A.value_nat, coupled_count, Nat.cast_sum]
  apply sum_congr rfl
  intro f _
  simpa only [Nat.card_fin] using p.word_count h sz (o.respects f)

theorem identify {a : ℝ → ℝ} (ha : PolynomialFn a)
    (eq : ∀ q : ℕ, (Nat.card (o.Coupled p q) : ℝ) = a q) :
    (fun x => ((p.word H h sz).glued A.exterior).value x x) = a :=
  PolynomialFn.ext ((p.word H h sz).poly A.exterior) ha
    (fun q => (A.count_nat p h sz q).trans (eq q))

theorem chrom_eq [Fintype Y] (G : SimpleGraph Y)
    (glue : ∀ q : ℕ, o.Coupled p q ≃ G.Coloring (Fin q)) (x : ℝ) :
    ((p.word H h sz).glued A.exterior).value x x = chrom G x := by
  exact congrFun (A.identify p h sz (polynomial_chrom G) fun q => by
    rw [chrom_nat, Nat.card_congr (glue q)]) x

end Forests
end Outside
end FiveMinus
