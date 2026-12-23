module

public import FiveMinus.Opposite

@[expose] public section

/-! Reassemble the two simple graphs of a cut sphere. Only the
boundary vertices occur on both sides. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Cycle
open SimpleGraph Finset
open scoped Classical
universe u v
variable {D : Type u} {I : Type v} [Fintype D] [Fintype I] {M : RotationSystem D}
  (C : M.Cycle I) (h : M.Sphere) (i : I)

theorem index_surjective : Function.Surjective (C.index h i) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨C.index_inj h i, ?_⟩).2
  rw [Fintype.card_fin]
  exact C.leftSide_perimeter i

theorem disjoint_inside (a : (C.rightSide i).Vertex) (j : Fin (C.leftDisc h i).order) :
    C.sideVertex (C.RSide i) a ≠
      C.sideVertex (C.LSide i) ((C.leftDisc h i).number (.inr j)) := by
  intro eq
  obtain ⟨t,ht⟩ := (C.common_vertices h i).mp ⟨⟨_,rfl⟩,⟨a,eq⟩⟩
  obtain ⟨b,rfl⟩ := C.index_surjective h i t
  have he := (C.left_tail h i b).trans ht
  have e := C.sideVertex_injective h (C.LSide i) he
  have contra := (C.leftDisc h i).number.injective
    (show (C.leftDisc h i).number (.inl b) = (C.leftDisc h i).number (.inr j) from e)
  cases contra

def combine : ((C.rightSide i).Vertex ⊕ Fin (C.leftDisc h i).order) ≃ M.Vertex := by
  let f := Sum.elim (C.sideVertex (C.RSide i))
    (fun j => C.sideVertex (C.LSide i) ((C.leftDisc h i).number (.inr j)))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (C.sideVertex_injective h _ eq)
    · exact (C.disjoint_inside h i x y eq).elim
    · exact (C.disjoint_inside h i y x eq.symm).elim
    · exact congrArg Sum.inr (Sum.inr.inj ((C.leftDisc h i).number.injective
        (C.sideVertex_injective h _ eq)))
  · rw [Fintype.card_sum, Fintype.card_fin, ← M.vertexCount_eq,
      ← (C.rightSide i).vertexCount_eq, ← (C.rightDisc h i).order_add_rimLength]
    have e : (C.rightDisc h i).rimLength = Fintype.card I := C.rightSide_perimeter i
    rw [e]
    have := C.cut_order h i
    omega

include h in
theorem side_edge (c : C.cut.Component) {a b : (C.cut.restrict c).Vertex}
    (e : (C.cut.restrict c).underlyingGraph.Adj a b) :
    M.underlyingGraph.Adj (C.sideVertex c a) (C.sideVertex c b) := by
  exact C.side_graph_le h c ⟨(C.sideVertex_injective h c).ne e.ne, a, b, e, rfl, rfl⟩

include h in
theorem cover_edge (simple : M.SimpleEdges) {a b : M.Vertex} (e : M.underlyingGraph.Adj a b) :
    (∃ x y, (C.rightSide i).underlyingGraph.Adj x y ∧
      C.sideVertex (C.RSide i) x = a ∧ C.sideVertex (C.RSide i) y = b) ∨
    (∃ x y, (C.leftSide i).underlyingGraph.Adj x y ∧
      C.sideVertex (C.LSide i) x = a ∧ C.sideVertex (C.LSide i) y = b) := by
  obtain ⟨_,d,rfl,rfl⟩ := e
  have aux (c : C.cut.Component) (eq : C.cut.component (.inl d) = c) :
      ∃ x y, (C.cut.restrict c).underlyingGraph.Adj x y ∧
        C.sideVertex c x = M.tail d ∧ C.sideVertex c y = M.head d := by
    let t : C.cut.ComponentDarts c := ⟨.inl d,eq⟩
    exact ⟨_,_,⟨(C.side_simpleEdges h simple c).noLoop t, t,rfl,rfl⟩,
      C.sideVertex_tail c t,C.sideVertex_head c t⟩
  rcases C.cut_components h.1 i (C.cut.component (.inl d)) with l | r
  · exact .inr (aux _ l)
  · exact .inl (aux _ r)

end FiveMinus.PlaneMap.RotationSystem.Cycle
