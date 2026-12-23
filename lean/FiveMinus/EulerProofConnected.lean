module

public import FiveMinus.EulerProofFrontier
public import FiveMinus.EulerProofInsert

@[expose] public section

/-! Connectivity of a maximal graph with a radial drawing. -/

noncomputable section
open Set Function FiveMinus

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} [Finite V] {G : SimpleGraph V} (d : PlaneDrawing G)

private theorem exists_boundary_vertex_of_tracePart {U : Set V} {y : ℂ}
    (hy : y ∈ d.tracePart G.edgeSet U) {f : TraceFace (d.trace G.edgeSet)}
    (hf : y ∈ closure f.carrierIn) :
    ∃ v ∈ U, d.complexPos v ∈ closure f.carrierIn := by
  by_cases hyV : y ∈ range d.complexPos
  · obtain ⟨v, rfl⟩ := hyV
    exact ⟨v, d.complexPos_mem_tracePart hy, hf⟩
  · rcases d.mem_tracePart.mp hy with ⟨v, _, hv⟩ | ⟨⟨a, b⟩, he, hv, hye⟩
    · exact (hyV ⟨v, hv⟩).elim
    · have h : G.Adj a b := he
      have hedge := d.edgeTrace_subset_frontier_of_incident h
        (show TraceIncident (d.openEdgeTrace s(a,b)) f from ⟨y, ⟨hye, hyV⟩, hf⟩)
      refine ⟨a, hv a (by simp), frontier_subset_closure (hedge ?_)⟩
      rw [d.edgeTrace_mk h]
      exact ⟨0, (d.complexArc h).source⟩

/-- Two graph components with minimum trace distance touch the closure of one face. -/
theorem exists_common_face_of_disconnected (hG : ¬G.Preconnected) :
    ∃ f : TraceFace (d.trace G.edgeSet), ∃ a b : V, ¬G.Reachable a b ∧
      d.complexPos a ∈ closure f.carrierIn ∧ d.complexPos b ∈ closure f.carrierIn := by
  classical
  change ¬ ∀ a b, G.Reachable a b at hG
  push Not at hG
  obtain ⟨a, b, hab⟩ := hG
  let U := {v : V | G.Reachable a v}
  let A := d.tracePart G.edgeSet U
  let B := d.tracePart G.edgeSet Uᶜ
  let K := d.trace G.edgeSet
  have ha : d.complexPos a ∈ A := d.mem_tracePart.mpr (.inl ⟨a, Reachable.rfl, rfl⟩)
  have hb : d.complexPos b ∈ B := d.mem_tracePart.mpr (.inl ⟨b, hab, rfl⟩)
  have hAB : A ∪ B = K := d.tracePart_union fun h =>
    ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩
  have hcompact : IsCompact (A ×ˢ B) := (d.tracePart_isCompact _ _).prod (d.tracePart_isCompact _ _)
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmin⟩ := hcompact.exists_isMinOn
    ⟨(d.complexPos a, d.complexPos b), ha, hb⟩
    (continuous_fst.dist continuous_snd).continuousOn
  have hnear (x : ℂ) (hx : x ∈ A) (y : ℂ) (hy : y ∈ B) : Dist.dist p q ≤ Dist.dist x y :=
    hmin (show (x, y) ∈ A ×ˢ B from ⟨hx, hy⟩)
  have hpq : p ≠ q := fun he => Set.disjoint_left.mp (d.tracePart_disjoint _ _) hp (he.symm ▸ hq)
  have hd : 0 < Dist.dist p q := dist_pos.mpr hpq
  let γ := _root_.Path.segment p q
  let E := γ '' Ioo 0 1
  have hET : E ⊆ Kᶜ := by
    rintro z ⟨t, ht, rfl⟩ hz
    rw [← hAB] at hz
    rcases hz with hzA | hzB
    · have h := hnear (γ t) hzA q hq
      have ht' : (t : ℝ) ∈ Ioo 0 1 := ht
      have hlt : Dist.dist (γ t) q < Dist.dist p q := by
        rw [show γ t = AffineMap.lineMap p q (t : ℝ) from rfl, dist_lineMap_right,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.2.le)]
        simpa only [one_mul] using mul_lt_mul_of_pos_right (show 1 - (t : ℝ) < 1 by linarith [ht'.1]) hd
      exact hlt.not_ge h
    · have h := hnear p hp (γ t) hzB
      have ht' : (t : ℝ) ∈ Ioo 0 1 := ht
      have hlt : Dist.dist p (γ t) < Dist.dist p q := by
        rw [show γ t = AffineMap.lineMap p q (t : ℝ) from rfl, dist_left_lineMap,
          Real.norm_eq_abs, abs_of_nonneg ht'.1.le]
        simpa only [one_mul] using mul_lt_mul_of_pos_right ht'.2 hd
      exact hlt.not_ge h
  have hE : IsPreconnected E := isPreconnected_Ioo.image _ γ.continuous.continuousOn
  obtain ⟨x, hx⟩ := (nonempty_Ioo.mpr (zero_lt_one : (0 : unitInterval) < 1)).image γ
  let f : TraceFace K := ConnectedComponents.mk ⟨x, hET hx⟩
  have hEf : E ⊆ f.carrierIn := by
    rw [ConnectedComponents.carrierIn_mk]
    exact hE.subset_connectedComponentIn hx hET
  have hpcl : p ∈ closure f.carrierIn := by
    apply closure_mono hEf
    rw [γ.closure_image_Ioo]
    exact ⟨0, γ.source⟩
  have hqcl : q ∈ closure f.carrierIn := by
    apply closure_mono hEf
    rw [γ.closure_image_Ioo]
    exact ⟨1, γ.target⟩
  obtain ⟨v, hvU, hv⟩ := d.exists_boundary_vertex_of_tracePart hp hpcl
  obtain ⟨w, hwU, hw⟩ := d.exists_boundary_vertex_of_tracePart hq hqcl
  exact ⟨f, v, w, fun h => hwU (hvU.trans h), hv, hw⟩

/-- A maximal planar graph with a radial drawing on a nonempty vertex set is connected. -/
theorem connected_of_maximal_radial [Nonempty V] (hm : Maximal IsPlanar G)
    (r : V → ℝ) (port : G.Dart → ℂ) (hr : ∀ v, d.RadialAt v (r v) port) : G.Connected := by
  refine ⟨?_⟩
  by_contra h
  obtain ⟨f, a, b, hab, hfa, hfb⟩ := d.exists_common_face_of_disconnected h
  have hne : a ≠ b := fun he => hab (he ▸ Reachable.rfl)
  exact hab (d.adj_of_radial_boundary_of_maximal hm hne (hr a) (hr b) hfa hfb).reachable

end SimpleGraph.PlaneDrawing
