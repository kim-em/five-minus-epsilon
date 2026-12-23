module

public import FiveMinus.EulerProofCounting
public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Topology.Path.Arc

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! Incidence at one interior point places the entire edge on the frontier of a face. -/

noncomputable section
open Set Function Metric

namespace FiveMinus

/-- An injective path in the plane has empty interior. -/
theorem interior_range_arc_eq_empty {a b : ℂ} (γ : Path a b) (hγ : Injective γ) :
    interior (range γ) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hz' : z ∈ closure (γ '' Ioo 0 1) := γ.closure_image_Ioo.symm ▸ interior_subset hz
  obtain ⟨_, hI, ⟨t, ht, rfl⟩⟩ := _root_.mem_closure_iff.mp hz' _ isOpen_interior hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (γ t) hI
  let B := Metric.ball (γ t) r \ {γ t}
  have hBr : B ⊆ range γ := fun _ hw => interior_subset (hball hw.1)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hB : IsPreconnected B := (TauCeti.isConnected_ball_sdiff_singleton hrank (γ t) hr).isPreconnected
  have hi := (γ.continuous.isClosedEmbedding hγ).isEmbedding.isInducing
  have hpre : IsPreconnected (γ ⁻¹' B) := hi.isPreconnected_image.mp (by
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hBr]
    exact hB)
  have hnhd : γ ⁻¹' Metric.ball (γ t) r ∈ nhds t :=
    γ.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht.1⟩ ⟨1, ht.2⟩).mp hnhd
  obtain ⟨l₀, hl', hl't⟩ := exists_between (show (l : ℝ) < t from hl)
  obtain ⟨u₀, htu', hu'⟩ := exists_between (show (t : ℝ) < u from hu)
  let l' : unitInterval := ⟨l₀, l.property.1.trans hl'.le, hl't.le.trans t.property.2⟩
  let u' : unitInterval := ⟨u₀, t.property.1.trans htu'.le, hu'.le.trans u.property.2⟩
  have hl' : l < l' := hl'
  have hl't : l' < t := hl't
  have htu' : t < u' := htu'
  have hu' : u' < u := hu'
  have hL : l' ∈ γ ⁻¹' B :=
    ⟨hsub ⟨hl', hl't.trans hu⟩, fun he => hl't.ne (hγ he)⟩
  have hU : u' ∈ γ ⁻¹' B :=
    ⟨hsub ⟨hl.trans htu', hu'⟩, fun he => htu'.ne' (hγ he)⟩
  have h := hpre.ordConnected.out hL hU (show t ∈ Icc l' u' from ⟨hl't.le, htu'.le⟩)
  exact h.2 (mem_singleton _)

theorem traceIncident_subset_parent {K T E : Set ℂ} (h : T ⊆ K) (hT : IsClosed T)
    (hE : IsPreconnected E) (hET : E ⊆ Tᶜ)
    {f : TraceFace K} (hf : TraceIncident E f) :
    E ⊆ (traceFaceMap h f).carrierIn := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
  obtain ⟨p, hpE, hp⟩ := hf
  let C := connectedComponentIn Tᶜ p
  obtain ⟨y, hyC, hyf⟩ := _root_.mem_closure_iff.mp hp C hT.isOpen_compl.connectedComponentIn
    (mem_connectedComponentIn (hET hpE))
  have hyK : y ∈ connectedComponentIn Kᶜ x.val := by
    rw [← ConnectedComponents.carrierIn_mk x]
    exact hyf
  have hyT := connectedComponentIn_mono x.val (compl_subset_compl.mpr h) hyK
  have hC : C = connectedComponentIn Tᶜ x.val := calc
    C = connectedComponentIn Tᶜ y := connectedComponentIn_eq hyC
    _ = _ := (connectedComponentIn_eq hyT).symm
  change E ⊆ (ConnectedComponents.mk (⟨x.val, compl_subset_compl.mpr h x.2⟩ : ↥Tᶜ)).carrierIn
  rw [ConnectedComponents.carrierIn_mk, ← hC]
  exact hE.subset_connectedComponentIn hpE hET

end FiveMinus

namespace SimpleGraph.PlaneDrawing
open FiveMinus
variable {V : Type*} [Finite V] {G : SimpleGraph V} (d : PlaneDrawing G)

private theorem bridge_openEdgeTrace_subset_frontier {a b : V} (h : G.Adj a b)
    (hb : G.IsBridge s(a,b)) {f : TraceFace (d.trace G.edgeSet)}
    (hf : TraceIncident (d.openEdgeTrace s(a,b)) f) :
    d.openEdgeTrace s(a,b) ⊆ frontier f.carrierIn := by
  let T := d.trace (G.edgeSet \ {s(a,b)})
  let K := d.trace G.edgeSet
  let E := d.openEdgeTrace s(a,b)
  let hTK : T ⊆ K := d.trace_mono sdiff_subset
  let m : TraceFace K → TraceFace T := traceFaceMap hTK
  have hT : IsClosed T := (d.trace_isCompact (toFinite _)).isClosed
  have hET : E ⊆ Tᶜ :=
    Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove G.edgeSet s(a,b))
  have hEp : E ⊆ (m f).carrierIn :=
    traceIncident_subset_parent hTK hT (d.openEdgeTrace_isPreconnected h) hET hf
  have hDo : IsOpen (m f).carrierIn := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (m f)
    rw [← hx, ConnectedComponents.carrierIn_mk]
    exact hT.isOpen_compl.connectedComponentIn
  have hEmpty : interior (d.edgeTrace s(a,b)) = ∅ := by
    rw [d.edgeTrace_mk h]
    exact interior_range_arc_eq_empty _ (d.complexArc_injective h)
  have hDense : Dense (d.edgeTrace s(a,b))ᶜ := by
    rw [dense_iff_closure_eq, closure_compl, hEmpty, compl_empty]
  have hUnion : T ∪ d.edgeTrace s(a,b) = K := d.trace_remove_union (show s(a,b) ∈ G.edgeSet from h)
  intro z hz
  refine ⟨_root_.mem_closure_iff.mpr ?_, ?_⟩
  · intro U hU hzU
    obtain ⟨y, ⟨hyU, hyp⟩, hyArc⟩ := _root_.mem_closure_iff.mp (hDense z) (U ∩ (m f).carrierIn)
      (hU.inter hDo) ⟨hzU, hEp hz⟩
    have hyT := ConnectedComponents.carrierIn_subset (m f) hyp
    have hyK : y ∈ Kᶜ := by
      rw [← hUnion, compl_union]
      exact ⟨hyT, hyArc⟩
    have hEq : m (ConnectedComponents.mk ⟨y, hyK⟩) = m f :=
      (ConnectedComponents.mem_carrierIn_iff.mp hyp).choose_spec
    have hyf := d.bridgeFaceMap_injective le_rfl h hb hEq
    exact ⟨y, hyU, ConnectedComponents.mem_carrierIn_iff.mpr ⟨hyK, hyf⟩⟩
  · intro hi
    exact (ConnectedComponents.carrierIn_subset f (interior_subset hi))
      (d.mem_trace.mpr (.inr ⟨s(a,b), h, hz.1⟩))

/-- If an open edge is incident to a face, its closed trace lies in the frontier of the face. -/
theorem edgeTrace_subset_frontier_of_incident {a b : V} (h : G.Adj a b)
    {f : TraceFace (d.trace G.edgeSet)} (hf : TraceIncident (d.openEdgeTrace s(a,b)) f) :
    d.edgeTrace s(a,b) ⊆ frontier f.carrierIn := by
  have hE : d.openEdgeTrace s(a,b) ⊆ frontier f.carrierIn := by
    by_cases hb : G.IsBridge s(a,b)
    · exact d.bridge_openEdgeTrace_subset_frontier h hb hf
    · exact d.openEdgeTrace_subset_frontier_of_incident h hb hf
  rw [d.edgeTrace_mk h, ← (d.complexArc h).closure_image_Ioo, ← d.openEdgeTrace_mk h]
  exact closure_minimal hE isClosed_frontier

/-- A finite drawing trace is nowhere dense in the plane. -/
theorem trace_compl_dense : Dense (d.trace G.edgeSet)ᶜ := by
  have hVertex : IsNowhereDense (range d.complexPos) := by
    have h : range d.complexPos = ⋃ v : V, {d.complexPos v} := by
      ext z
      simp [eq_comm]
    rw [h]
    exact IsNowhereDense.iUnion fun v =>
      isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton (d.complexPos v))
  have hEdge : IsNowhereDense (⋃ e ∈ G.edgeSet, d.edgeTrace e) := by
    have h : (⋃ e ∈ G.edgeSet, d.edgeTrace e) = ⋃ e : G.edgeSet, d.edgeTrace e.val := by
      ext z
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨e, hE, hz⟩ => ⟨⟨e, hE⟩, hz⟩, fun ⟨⟨e, hE⟩, hz⟩ => ⟨e, hE, hz⟩⟩
    rw [h]
    apply IsNowhereDense.iUnion
    rintro ⟨⟨a, b⟩, he⟩
    have h : G.Adj a b := he
    rw [d.edgeTrace_mk h]
    exact (isCompact_range (d.complexArc h).continuous).isClosed.isNowhereDense_iff.mpr
      (interior_range_arc_eq_empty _ (d.complexArc_injective h))
  rw [← interior_eq_empty_iff_dense_compl, ←
    (d.trace_isCompact (toFinite G.edgeSet)).isClosed.isNowhereDense_iff]
  exact hVertex.union hEdge

/-- The closures of the faces of a finite drawing cover the plane. -/
theorem exists_traceFace_closure (z : ℂ) :
    ∃ f : TraceFace (d.trace G.edgeSet), z ∈ closure f.carrierIn := by
  have : Finite (TraceFace (d.trace G.edgeSet)) := d.finite_traceFaces
  have hz := d.trace_compl_dense z
  have hcover : (⋃ f : TraceFace (d.trace G.edgeSet), f.carrierIn) = (d.trace G.edgeSet)ᶜ :=
    ConnectedComponents.iUnion_carrierIn
  rw [← hcover, closure_iUnion_of_finite] at hz
  exact mem_iUnion.mp hz

end SimpleGraph.PlaneDrawing
