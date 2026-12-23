module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.Path
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Planarity means a drawing by simple arcs in the real plane.
-/
noncomputable section
namespace SimpleGraph
open scoped Classical
universe u
variable {V : Type u}

/-- A drawing with simple edge arcs whose interiors avoid all vertices
and are pairwise disjoint for distinct undirected edges. -/
structure PlaneDrawing (G : SimpleGraph V) where
  pos : V ↪ ℝ × ℝ
  arc : ∀ {u v}, G.Adj u v → _root_.Path (pos u) (pos v)
  simple : ∀ {u v} (h : G.Adj u v), Function.Injective (arc h)
  reverse : ∀ {u v} (h : G.Adj u v), arc h.symm = (arc h).symm
  clear : ∀ {u v} (h : G.Adj u v) (t : unitInterval), t ≠ 0 → t ≠ 1 →
    ∀ w, arc h t ≠ pos w
  disjoint : ∀ {u v a b} (h : G.Adj u v) (k : G.Adj a b)
    (s t : unitInterval), s ≠ 0 → s ≠ 1 → arc h s = arc k t →
    (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- A graph is planar when it admits a crossing-free drawing in the real plane. -/
def IsPlanar (G : SimpleGraph V) : Prop := Nonempty (PlaneDrawing G)

theorem IsPlanar.mono {G H : SimpleGraph V} (h : H.IsPlanar) (le : G ≤ H) : G.IsPlanar := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.pos, fun e => d.arc (le e), fun e => d.simple (le e),
    fun e => d.reverse (le e), fun e => d.clear (le e),
    fun e f => d.disjoint (le e) (le f)⟩⟩

theorem IsPlanar.comap {W : Type*} {G : SimpleGraph V} (h : G.IsPlanar) (f : W ↪ V) :
    (G.comap f).IsPlanar := by
  obtain ⟨d⟩ := h
  refine ⟨⟨f.trans d.pos, fun e => d.arc (SimpleGraph.comap_adj.mp e),
    fun e => d.simple (SimpleGraph.comap_adj.mp e),
    fun e => d.reverse (SimpleGraph.comap_adj.mp e),
    fun e t h₀ h₁ w => d.clear (SimpleGraph.comap_adj.mp e) t h₀ h₁ (f w), ?_⟩⟩
  intro a b c e h k s t h₀ h₁ he
  have q := d.disjoint (SimpleGraph.comap_adj.mp h) (SimpleGraph.comap_adj.mp k) s t h₀ h₁ he
  simpa using q

end SimpleGraph
