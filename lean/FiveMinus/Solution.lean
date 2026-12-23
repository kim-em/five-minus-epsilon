module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
public import Mathlib.Topology.Path
public import Mathlib.Topology.Instances.Real.Lemmas

public import FiveMinus.Interval

public section

namespace FiveMinus.Palomar

open scoped Classical

variable {V : Type*}

/-- A graph is planar if it admits a drawing by simple arcs in the plane.
Reversing an edge reverses its arc. Arc interiors avoid all vertices
and are disjoint for distinct undirected edges. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ (pos : V ↪ ℝ × ℝ) (arc : ∀ {u v}, G.Adj u v → Path (pos u) (pos v)),
    (∀ {u v} (e : G.Adj u v), Function.Injective (arc e)) ∧
    (∀ {u v} (e : G.Adj u v), arc e.symm = (arc e).symm) ∧
    (∀ {u v} (e : G.Adj u v) (t : unitInterval), t ≠ 0 → t ≠ 1 →
      ∀ w, arc e t ≠ pos w) ∧
    (∀ {u v a b} (e : G.Adj u v) (f : G.Adj a b) (s t : unitInterval),
      s ≠ 0 → s ≠ 1 → arc e s = arc f t → (u = a ∧ v = b) ∨ (u = b ∧ v = a))

/-- The 5−ε colour theorem. -/
theorem five_minus_epsilon [Fintype V] (G : SimpleGraph V) (hG : IsPlanar G)
    (x : ℝ) (hx : 5 - 1 / (10 : ℝ) ^ (10 ^ (10 ^ 5 : ℕ) : ℕ) ≤ x) :
    0 < G.chromaticPolynomial.eval₂ (Int.castRingHom ℝ) x := by
  obtain ⟨pos, arc, simple, reverse, clear, disjoint⟩ := hG
  exact FiveMinus.chromaticPolynomial_pos G
    ⟨⟨pos, @arc, @simple, @reverse, @clear, @disjoint⟩⟩ hx

end FiveMinus.Palomar
