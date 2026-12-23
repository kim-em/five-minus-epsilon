module

public import FiveMinus.ChartJoin
public import FiveMinus.StarRebase
public import FiveMinus.TestHost
public import FiveMinus.TestFour
public import FiveMinus.StarObstruction

@[expose] public section

/-! Local replacements and degree obstructions in the numbering of a chart. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Chart

open Discharge Finset SimpleGraph
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc} {k m : ℕ}
variable (B : Chart P k m)

/-- The numbering is a graph isomorphism with the vertices of the map. -/
def graphIso : B.graph ≃g M.underlyingGraph := ⟨B.num, fun {_ _} => Iff.rfl⟩

/-- The front numbers every dart of the original outside face. -/
theorem front_surj {d : D} (hd : M.face d = P.outside) : ∃ i, B.front.dart i = d := by
  let f (i : Fin k) : {d : D // M.face d = P.outside} := ⟨B.front.dart i, B.facial i⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => B.front.dart.injective (congrArg Subtype.val h), by
      rw [Fintype.card_fin, B.length]
      rfl⟩
  obtain ⟨i, hi⟩ := hf.2 ⟨d, hd⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem mem_rim_iff {x : M.Vertex} : x ∈ P.rim ↔ ∃ i, B.num (.inl i) = x := by
  constructor
  · intro h
    obtain ⟨d, _, hd⟩ := mem_image.mp h
    obtain ⟨i, hi⟩ := B.front_surj d.property
    exact ⟨i, (B.rim i).trans ((congrArg M.tail hi).trans hd)⟩
  · rintro ⟨i, rfl⟩
    rw [B.rim]
    exact mem_image.mpr ⟨⟨B.front.dart i, B.facial i⟩, mem_univ _, rfl⟩

theorem num_mem_rim_iff (x : Fin k ⊕ Fin m) :
    B.num x ∈ P.rim ↔ x ∈ univ.image Sum.inl := by
  rw [B.mem_rim_iff]
  constructor
  · rintro ⟨i, h⟩
    exact mem_image.mpr ⟨i, mem_univ _, B.num.injective h⟩
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact ⟨i, rfl⟩

/-- The chart inherits a drawing from its own front and numbering. -/
theorem drawn : Drawn.{u} B.graph Sum.inl := by
  let A : M.BoundaryOrder k := ⟨B.front.dart, B.front.next_dart⟩
  have h : Drawn.{u} M.underlyingGraph B.front.boundaryVertex :=
    ⟨⟨B.front.frame⟩, A.crossFree P.sphere⟩
  exact h.restrict B.num.toEmbedding B.rim le_rfl

abbrev ambient := SupportedPatch.ambient B.graph.edgeFinset
abbrev rimGraph (_ : Chart P k m) := SupportedPatch.rim (cycleGraph k) m

theorem ambient_graph : B.ambient.graph = B.graph := by
  change components B.graph.edgeFinset = B.graph
  rw [components, coe_edgeFinset, fromEdgeSet_edgeSet]

theorem rimGraph_edges ⦃i j : Fin k⦄ (h : (cycleGraph k).Adj i j) :
    B.rimGraph.graph.Adj (.inl i) (.inl j) :=
  ⟨Sum.inl_injective.ne h.ne, i, j, h, rfl, rfl⟩

theorem ambient_supported : Supported.{u} B.ambient.graph Sum.inl B.ambient.live := by
  rw [B.ambient_graph]
  exact B.drawn.support (fun _ => mem_univ _)

theorem ambient_degree (x : Fin k ⊕ Fin m) :
    (B.ambient.test.neighbors x).card = M.underlyingGraph.degree (B.num x) := by
  have he : B.ambient.test.neighbors x = B.graph.neighborFinset x := by
    ext y
    rw [NamedTest.mem_neighbors, mem_neighborFinset]
    change (y ∈ univ ∧ B.ambient.graph.Adj x y) ↔ B.graph.Adj x y
    simp only [mem_univ, B.ambient_graph, true_and]
  rw [he, card_neighborFinset_eq_degree]
  exact (B.graphIso.degree_eq x).symm

section Witness

variable {W : Type u} [Fintype W] (o : Outside (cycleGraph k) W)
variable (ho : Function.Injective o.b) (Q : Backing o.G o.b) (hm : 0 < m)
variable (fit : 4 * (k + m) ≤ 3 * L)
variable (w : (B.decomp o ho Q hm fit).Witness B.graph.edgeFinset rfl (Piece.whole _))

abbrev evaluation : StarEvaluation (Fin k ⊕ Fin m) := w.starEvaluation (B.decomp o ho Q hm fit)

theorem evaluation_rim : (B.evaluation o ho Q hm fit w).rim = univ.image Sum.inl := rfl

/-- Every proper hosted test is admissible for the chart's witness. -/
theorem admits {t : NamedTest (Fin k ⊕ Fin m)} (ht : t.Hosted.{u} Sum.inl)
    (hs : t.live ⊂ univ) : (B.evaluation o ho Q hm fit w).admissible t :=
  ht.admit o Q.frame ho contractionClosed eulerBound B.front.length fit (by simp) hs

theorem rootedCritical :
    (B.evaluation o ho Q hm fit w).RootedCritical B.graph univ := by
  have h := w.rootedCritical (B.decomp o ho Q hm fit) (fun x hx =>
    B.graph.not_isDiag_of_mem_edgeFinset hx (Sym2.mk_isDiag_iff.mpr rfl))
  have hg : components B.graph.edgeFinset = B.graph := B.ambient_graph
  change (B.evaluation o ho Q hm fit w).RootedCritical (components B.graph.edgeFinset) univ at h
  rwa [hg] at h

theorem minimalZero : SupportedGraph.MinimalZero (B.evaluation o ho Q hm fit w)
    B.rimGraph B.ambient := by
  obtain ⟨col⟩ := five_colour contractionClosed eulerBound (B.join o) (B.planar o ho Q)
  have hrim : B.rimGraph.Below B.ambient := by
    refine ⟨subset_univ _, ?_⟩
    change B.rimGraph.graph ≤ B.ambient.graph
    rw [B.ambient_graph]
    rintro _ _ ⟨_, i, j, hij, rfl, rfl⟩
    exact B.proper hij
  exact w.minimalZero (B.decomp o ho Q hm fit) col B.rimGraph rfl hrim B.rimGraph_edges

theorem canRepeat {x : Fin k ⊕ Fin m} (hx : B.num x ∉ P.rim) :
    (B.evaluation o ho Q hm fit w).CanRepeat B.ambient.test x := by
  have off (i : Fin k) : Sum.inl i ≠ x := by
    rintro rfl
    exact hx (B.mem_rim_iff.mpr ⟨i, rfl⟩)
  exact (NamedTest.hosted_graph B.ambient_supported).canRepeat off (mem_univ _)
    B.ambient.graph.irrefl Subset.rfl (fun _ => B.admits o ho Q hm fit w)

include w in
theorem minimumDegree (x : M.Vertex) (hx : x ∉ P.rim) : 5 ≤ M.underlyingGraph.degree x := by
  obtain ⟨y, rfl⟩ := B.num.surjective x
  rw [← B.ambient_degree]
  have hy : y ∉ (B.evaluation o ho Q hm fit w).rim :=
    fun h => hx ((B.num_mem_rim_iff y).mpr h)
  have hrep := B.canRepeat o ho Q hm fit w hx
  change (B.evaluation o ho Q hm fit w).CanRepeat (NamedTest.ofGraph B.ambient.graph univ) y at hrep
  rw [B.ambient_graph] at hrep
  change 5 ≤ ((NamedTest.ofGraph B.ambient.graph univ).neighbors y).card
  rw [B.ambient_graph]
  exact (B.rootedCritical o ho Q hm fit w).degree_ge_five (mem_univ _) hy hrep

include w in
/-- Four interior fives on a cycle force both diagonals in a critical chart. -/
private theorem noFourFives_oriented (v : Fin 4 ↪ M.Vertex)
    (interior : ∀ i, v i ∉ P.rim)
    (step : ∀ i, M.underlyingGraph.Adj (v i) (v (i + 1)))
    (five : ∀ i, M.underlyingGraph.degree (v i) = 5)
    (no13 : ¬ M.underlyingGraph.Adj (v 1) (v 3)) : False := by
  let e := v.trans B.num.symm.toEmbedding
  have he (i : Fin 4) : B.num (e i) = v i := B.num.apply_symm_apply (v i)
  let C : FourCycle B.graph univ := by
    refine ⟨e, fun _ => mem_univ _, ?_, ?_⟩
    · intro i
      change M.underlyingGraph.Adj (B.num (e i)) (B.num (e (i + 1)))
      rw [he, he]
      exact step i
    · intro i
      rw [← B.ambient_graph]
      change (B.ambient.test.neighbors (e i)).card = 5
      rw [B.ambient_degree, he]
      exact five i
  have off (i : Fin k) (j : Fin 4) : Sum.inl i ≠ C.vertex j := by
    intro h
    apply interior j
    exact B.mem_rim_iff.mpr ⟨i, (congrArg B.num h).trans (he j)⟩
  have hint (i : Fin 4) : C.vertex i ∉ (B.evaluation o ho Q hm fit w).rim :=
    fun h => interior i (he i ▸ (B.num_mem_rim_iff _).mpr h)
  have g : Supported.{u} B.graph Sum.inl (univ : Finset (Fin k ⊕ Fin m)) :=
    B.drawn.support (fun _ => mem_univ _)
  have red := C.reductionPlan_of_supported g off (fun _ => B.admits o ho Q hm fit w)
  have att := C.attachmentPlan_of_supported g off (fun _ => B.admits o ho Q hm fit w)
  refine C.obstruction_of_critical red att hint (B.rootedCritical o ho Q hm fit w) ?_
  intro h
  change M.underlyingGraph.Adj (B.num (e 1)) (B.num (e 3)) at h
  simp only [he] at h
  exact no13 h

include w in
/-- Four interior fives on a cycle are impossible when at most one diagonal is present. -/
theorem noFourFives (v : Fin 4 ↪ M.Vertex)
    (interior : ∀ i, v i ∉ P.rim)
    (step : ∀ i, M.underlyingGraph.Adj (v i) (v (i + 1)))
    (five : ∀ i, M.underlyingGraph.degree (v i) = 5)
    (noK4 : ¬ (M.underlyingGraph.Adj (v 0) (v 2) ∧ M.underlyingGraph.Adj (v 1) (v 3))) : False := by
  by_cases h13 : M.underlyingGraph.Adj (v 1) (v 3)
  · let r : Fin 4 ↪ M.Vertex :=
      ⟨fun i => v (i + 1), fun i j h => by have := v.injective h; omega⟩
    refine B.noFourFives_oriented o ho Q hm fit w r
      (fun i => interior (i + 1)) ?_ (fun i => five (i + 1)) ?_
    · intro i
      exact step (i + 1)
    · intro h
      exact noK4 ⟨h.symm, h13⟩
  · exact B.noFourFives_oriented o ho Q hm fit w v interior step five h13

end Witness
end FiveMinus.PlaneMap.RotationSystem.Chart
