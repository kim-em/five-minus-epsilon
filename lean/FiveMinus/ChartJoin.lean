module

public import FiveMinus.Chart
public import FiveMinus.Endpoint

@[expose] public section

/-! Gluing a numbered disc to an exterior with a backed rim. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Chart

open SimpleGraph Equiv
open scoped Classical

universe u

variable {D W : Type u} [Fintype D] [Fintype W]
  {M : RotationSystem D} {P : M.Disc} {k m : ℕ} (B : Chart P k m)
  (o : Outside (cycleGraph k) W)

/-- Each edge of the numbered rim is an edge of the chart graph. -/
theorem proper {i j : Fin k} (e : (cycleGraph k).Adj i j) :
    B.graph.Adj (.inl i) (.inl j) := by
  have step (i j : Fin k) (hne : i ≠ j) (hnext : j = finRotate k i) :
      B.graph.Adj (.inl i) (.inl j) := by
    change M.underlyingGraph.Adj (B.num (.inl i)) (B.num (.inl j))
    rw [B.rim, B.rim]
    refine ⟨B.front.boundaryVertex.injective.ne hne, B.front.dart i, rfl, ?_⟩
    change M.head (B.front.dart i) = M.tail (B.front.dart j)
    rw [hnext, ← B.cyclic, M.tail_facePerm]
  have := i.neZero
  have hk : 1 < k := by have := B.front.length; omega
  rcases cycleGraph_adj'.mp e with h | h
  · have t : i - j = 1 := Fin.ext (h.trans (Nat.mod_eq_of_lt hk).symm)
    exact (step j i e.ne.symm (by rw [finRotate_apply, ← t, add_comm, sub_add_cancel])).symm
  · have t : j - i = 1 := Fin.ext (h.trans (Nat.mod_eq_of_lt hk).symm)
    exact step i j e.ne (by rw [finRotate_apply, ← t, add_comm, sub_add_cancel])

/-- The ordinary union along the chart's numbered boundary. -/
def join : SimpleGraph (W ⊕ Fin m) :=
  o.G.map Sum.inl ⊔ B.graph.map o.joinMap

private def chartFrame : Book.Frame.{u} B.graph Sum.inl :=
  B.front.frame.restrict B.num.toEmbedding le_rfl B.rim

omit [Fintype W] in
/-- The exposed sides of the chart and the backing give a planar drawing of the union. -/
theorem planar (ho : Function.Injective o.b) (Q : Backing o.G o.b) :
    (B.join o).IsPlanar :=
  Book.Frame.planarJoin o Q.frame B.chartFrame ho contractionClosed

theorem noCrossing : (ordinary B.graph.edgeFinset).fill.NoCrossing := by
  let rim : M.BoundaryOrder k := ⟨B.front.dart, B.front.next_dart⟩
  apply rim.noncrossing P.sphere B.num.toEmbedding _ B.rim
  intro x y h _
  have he : B.graph.Adj x y := by
    simpa [ordinary, Insert.fill] using h
  exact he.2

def graphUnion (ho : Function.Injective o.b) : GraphUnion (B.join o) o B.graph where
  e := Equiv.refl _
  outer := fun h => .inl ⟨Sum.inl_injective.ne h.ne, _, _, h, rfl, rfl⟩
  inner := fun h => .inr
    ⟨(Sum.map_injective.mpr ⟨ho, Function.injective_id⟩).ne h.ne, _, _, h, rfl, rfl⟩
  cover := by
    rintro x y (⟨_, a, b, h, ha, hb⟩ | ⟨_, a, b, h, ha, hb⟩)
    · exact .inl ⟨a, b, h, ha, hb⟩
    · exact .inr ⟨a, b, h, ha, hb⟩

/-- Decompose the joined graph with the original chart as its filling. -/
def decomp (ho : Function.Injective o.b) (Q : Backing o.G o.b)
    (hm : 0 < m) (fit : 4 * (k + m) ≤ 3 * L) : Decomposition (B.join o) o L :=
  (B.graphUnion o ho).decomposition (B.planar o ho Q) ho eulerBound B.front.length hm
    (by omega) B.noCrossing (o.augmentation Q.frame contractionClosed)

end FiveMinus.PlaneMap.RotationSystem.Chart
