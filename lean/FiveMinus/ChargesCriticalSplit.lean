module

public import FiveMinus.ChartPin
public import FiveMinus.CriticalInduction
public import FiveMinus.PlaneMapIdentifiedCritical
public import FiveMinus.ChargesRestoredInduction
public import FiveMinus.InteriorCountsSplit

@[expose] public section

/-! The actual local spokes and smaller-disc induction give a splitting
witness for the numbered discharging counts. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open FiveMinus.Discharge Split Finset SimpleGraph
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem supported_degree_eq {G : SupportedGraph M.Vertex} (hg : G.graph = M.underlyingGraph)
    (v : M.Vertex) : (G.test.neighbors v).card = M.underlyingGraph.degree v := by
  have eq : G.test.neighbors v = M.underlyingGraph.neighborFinset v := by
    ext x
    rw [NamedTest.mem_neighbors, SimpleGraph.mem_neighborFinset]
    change x ∈ G.live ∧ G.graph.Adj v x ↔ M.underlyingGraph.Adj v x
    rw [← hg]
    exact ⟨And.right, fun h => ⟨G.supported h.symm, h⟩⟩
  rw [eq, SimpleGraph.card_neighborFinset_eq_degree]

theorem degree_five_interior_name (i : Fin P.order) :
    (P.number (.inr i) ∉ P.rim ∧ M.underlyingGraph.degree (P.number (.inr i)) = 5) ↔
      P.actualCounts.degree i = 5 := by
  have eq := P.chart.graphIso.degree_eq (.inr i)
  change M.underlyingGraph.degree (P.number (.inr i)) = P.graph.degree (.inr i) at eq
  rw [eq, P.graph_degree_eq]
  exact ⟨And.right, fun h => ⟨P.number_off i, h⟩⟩

theorem no_five_interior_boundary (i : Fin P.rimLength) :
    ¬ (P.number (.inl i) ∉ P.rim ∧ M.underlyingGraph.degree (P.number (.inl i)) = 5) :=
  fun h => h.1 (P.boundary_mem i)

/-- Pin, restore and apply induction to each proper part of the actual split. -/
theorem Critical.splitWitness (crit : P.Critical) (smaller : SmallerDiscs.{u} M.edgeCount)
    (len : ∀ f, 3 ≤ M.perimeter f) (chordless : P.NoRimChords)
    (L : M.FiveSpokes) {a x b : Fin P.order} {oppositeFive : Prop}
    (nameA : L.neighbor 0 = P.number (.inr a)) (nameX : L.neighbor 1 = P.number (.inr x))
    (nameB : L.neighbor 2 = P.number (.inr b))
    (center : L.center ∉ P.rim) (degree : Fintype.card {d : D // M.tail d = L.center} = 5)
    (yz : L.neighbor 3 ∉ P.rim ∨ L.neighbor 4 ∉ P.rim)
    (tri₀ : M.perimeter (M.face (L.spoke 1)) = 3) (tri₁ : M.perimeter (M.face (L.spoke 2)) = 3)
    (opposite :
      (L.neighbor 3 ∉ P.rim ∧ M.underlyingGraph.degree (L.neighbor 3) = 5 ∨
        L.neighbor 4 ∉ P.rim ∧ M.underlyingGraph.degree (L.neighbor 4) = 5) ↔ oppositeFive) :
    Nonempty (SplitWitness P.actualCounts a x b oppositeFive) := by
  have ind : P.LeftCutInduction := Critical.cuts (P := P) crit smaller
  have hs : M.SimpleEdges := crit.1
  have short : M.EmptySideThrough P.sphere L.center := ShortCutInduction.emptySideThrough P (LeftCutInduction.shortCuts P ind) len L.center center
  have hdegree : M.underlyingGraph.degree L.center = 5 := by
    let G : SupportedGraph M.Vertex := ⟨univ, M.underlyingGraph, fun _ => mem_univ _⟩
    rw [← supported_degree_eq (G := G) rfl, supported_neighbors_card hs rfl]
    exact degree
  obtain ⟨_, k, m, B, W, inst, o, ho, Q, hm, fit, ⟨w⟩⟩ := crit
  obtain ⟨R, S, hsp, hA, _, hB, T, hT⟩ := B.pinSplit o ho Q hm fit w hs L short hdegree center
    (nameA.symm ▸ P.number_off a) (nameB.symm ▸ P.number_off b) (nameX.symm ▸ P.number_off x)
    yz tri₀ tri₁ (fun f _ => len f)
  have critH := S.identified_critical B o ho Q hm fit w T hT
  have indH := critH.induction (smaller _ S.identified_edges_lt critH)
  refine ⟨S.actualWitness chordless (hA.trans nameA) ?_ (hB.trans nameB) ?_ indH
    (S.fillingInduction_of_leftCuts ind)⟩
  · exact (congrArg (fun t : M.FiveSpokes => t.neighbor 1) hsp).trans nameX
  · unfold SupportedGraph.SplitPlacement.OppositeFive
    change (S.spokes.neighbor 3 ∉ P.rim ∧ (R.original.test.neighbors (S.spokes.neighbor 3)).card = 5 ∨
      S.spokes.neighbor 4 ∉ P.rim ∧ (R.original.test.neighbors (S.spokes.neighbor 4)).card = 5) ↔ _
    rwa [hsp, supported_degree_eq R.originalGraph, supported_degree_eq R.originalGraph]

end FiveMinus.PlaneMap.RotationSystem.Disc
