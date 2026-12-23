module

public import FiveMinus.EulerProofTrace
public import FiveMinus.EulerProofFaces

@[expose] public section

/-! A bridge has only one incident face. -/

noncomputable section
open Set Function FiveMinus

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (d : PlaneDrawing G)

/-- Trace of the vertices in `U` and of the edges in `S` with both endpoints in `U`. -/
def tracePart (S : Set (Sym2 V)) (U : Set V) : Set ℂ :=
  d.complexPos '' U ∪ ⋃ e ∈ S ∩ {e | ∀ v ∈ e, v ∈ U}, d.edgeTrace e

theorem mem_tracePart {S : Set (Sym2 V)} {U : Set V} {z : ℂ} :
    z ∈ d.tracePart S U ↔ z ∈ d.complexPos '' U ∨
      ∃ e ∈ S, (∀ v ∈ e, v ∈ U) ∧ z ∈ d.edgeTrace e := by
  simp only [tracePart, mem_union, mem_iUnion, exists_prop, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem tracePart_subset_trace (S : Set (Sym2 V)) (U : Set V) :
    d.tracePart S U ⊆ d.trace S := by
  intro z hz
  rcases d.mem_tracePart.mp hz with ⟨v, hv, hvz⟩ | ⟨e, he, _, hze⟩
  · exact d.mem_trace.mpr (.inl ⟨v, hvz⟩)
  · exact d.mem_trace.mpr (.inr ⟨e, he, hze⟩)

theorem tracePart_isCompact [Finite V] (S : Set (Sym2 V)) (U : Set V) :
    IsCompact (d.tracePart S U) :=
  ((toFinite U).image _).isCompact.union
    ((toFinite (S ∩ {e | ∀ v ∈ e, v ∈ U})).isCompact_biUnion fun e _ => d.edgeTrace_isCompact e)

theorem complexPos_mem_tracePart {S : Set (Sym2 V)} {U : Set V} {v : V}
    (hv : d.complexPos v ∈ d.tracePart S U) : v ∈ U := by
  rcases d.mem_tracePart.mp hv with ⟨w, hw, hwv⟩ | ⟨e, he, heU, a, b, hab, rfl, hz⟩
  · exact d.complexPos_injective hwv ▸ hw
  · rcases d.complexArc_of_vertex hab hz with rfl | rfl
    · exact heU v (by simp)
    · exact heU v (by simp)

theorem tracePart_disjoint (S : Set (Sym2 V)) (U : Set V) :
    Disjoint (d.tracePart S U) (d.tracePart S Uᶜ) := by
  rw [Set.disjoint_left]
  rintro z hz hz'
  have hv : z ∈ range d.complexPos := by
    rcases d.mem_tracePart.mp hz with ⟨v, _, rfl⟩ | ⟨e, he, heU, hze⟩
    · exact mem_range_self v
    rcases d.mem_tracePart.mp hz' with ⟨v, _, rfl⟩ | ⟨f, hf, hfU, hzf⟩
    · exact mem_range_self v
    have hef : e ≠ f := by
      rintro rfl
      obtain ⟨v, w⟩ := e
      have hv : v ∈ s(v,w) := by simp
      exact hfU v hv (heU v hv)
    exact d.edgeTrace_inter_subset_vertices hef ⟨hze, hzf⟩
  obtain ⟨v, rfl⟩ := hv
  exact d.complexPos_mem_tracePart hz' (d.complexPos_mem_tracePart hz)

theorem tracePart_union {H : SimpleGraph V} {U : Set V}
    (hU : ∀ {a b : V}, H.Adj a b → (a ∈ U ↔ b ∈ U)) :
    d.tracePart H.edgeSet U ∪ d.tracePart H.edgeSet Uᶜ = d.trace H.edgeSet := by
  refine Subset.antisymm (union_subset (d.tracePart_subset_trace _ _) (d.tracePart_subset_trace _ _)) ?_
  intro z hz
  rcases d.mem_trace.mp hz with ⟨v, rfl⟩ | ⟨e, he, hze⟩
  · by_cases hv : v ∈ U
    · exact .inl (d.mem_tracePart.mpr (.inl ⟨v, hv, rfl⟩))
    · exact .inr (d.mem_tracePart.mpr (.inl ⟨v, hv, rfl⟩))
  · obtain ⟨a, b⟩ := e
    have h := hU (show H.Adj a b from he)
    by_cases ha : a ∈ U
    · apply Or.inl
      refine d.mem_tracePart.mpr (.inr ⟨s(a,b), he, ?_, hze⟩)
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ha
      · exact h.mp ha
    · apply Or.inr
      refine d.mem_tracePart.mpr (.inr ⟨s(a,b), he, ?_, hze⟩)
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ha
      · exact fun hb => ha (h.mpr hb)

private theorem edgeTrace_inter_part_subset {a b v : V} (h : G.Adj a b)
    {H : SimpleGraph V} {U : Set V} (he : s(a,b) ∉ H.edgeSet)
    (hv : ∀ w ∈ U, w = a ∨ w = b → w = v) :
    d.edgeTrace s(a,b) ∩ d.tracePart H.edgeSet U ⊆ {d.complexPos v} := by
  rintro z ⟨hz, hzU⟩
  have hzv : z ∈ range d.complexPos := by
    rcases d.mem_tracePart.mp hzU with ⟨w, _, rfl⟩ | ⟨e, hE, _, hze⟩
    · exact mem_range_self w
    have hen : s(a,b) ≠ e := by rintro rfl; exact he hE
    exact d.edgeTrace_inter_subset_vertices hen ⟨hz, hze⟩
  obtain ⟨w, rfl⟩ := hzv
  rw [d.edgeTrace_mk h] at hz
  have hw := hv w (d.complexPos_mem_tracePart hzU) (d.complexArc_of_vertex h hz)
  exact congrArg d.complexPos hw

theorem bridgeFaceMap_injective [Finite V] {B : SimpleGraph V} (hBG : B ≤ G)
    {a b : V} (h : B.Adj a b) (he : B.IsBridge s(a,b)) :
    Injective (traceFaceMap (d.trace_mono (sdiff_subset :
      B.edgeSet \ {s(a,b)} ⊆ B.edgeSet))) := by
  let H := B.deleteEdges {s(a,b)}
  let U := {w | H.Reachable a w}
  let T := d.tracePart H.edgeSet U
  let T' := d.tracePart H.edgeSet Uᶜ
  let S := d.edgeTrace s(a,b)
  have hab : ¬H.Reachable a b := he
  have ha : a ∈ U := .rfl
  have hb : b ∉ U := hab
  have hDel : s(a,b) ∉ H.edgeSet := by simp [H, edgeSet_deleteEdges]
  have hTrace : T ∪ T' = d.trace (B.edgeSet \ {s(a,b)}) := by
    rw [← edgeSet_deleteEdges]
    exact d.tracePart_union fun h =>
      ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩
  have hAll : S ∪ (T ∪ T') = d.trace B.edgeSet := by
    rw [hTrace, union_comm]
    exact d.trace_remove_union (show s(a,b) ∈ B.edgeSet from h)
  have hST : IsPreconnected (S ∩ T) := by
    apply Set.Subsingleton.isPreconnected
    apply subsingleton_of_subset_singleton (a := d.complexPos a)
    exact d.edgeTrace_inter_part_subset (hBG h) hDel (by
      rintro w hw (rfl | rfl)
      · rfl
      · exact (hb hw).elim)
  have hST' : IsPreconnected ((S ∪ T) ∩ T') := by
    rw [union_inter_distrib_right, (d.tracePart_disjoint H.edgeSet U).inter_eq, union_empty]
    apply Set.Subsingleton.isPreconnected
    apply subsingleton_of_subset_singleton (a := d.complexPos b)
    exact d.edgeTrace_inter_part_subset (hBG h) hDel (by
      rintro w hw (rfl | rfl)
      · exact (hw ha).elim
      · rfl)
  have hS : IsPreconnected Sᶜ := by
    change IsPreconnected (d.edgeTrace s(a,b))ᶜ
    rw [d.edgeTrace_mk (hBG h)]
    exact ((d.complexArc (hBG h)).isConnected_compl_range_of_injective
      (d.complexArc_injective (hBG h))).isPreconnected
  have htransport (K K' : Set ℂ) (hK : K = S ∪ (T ∪ T')) (hK' : K' = T ∪ T')
      (hsub : K' ⊆ K) : Injective (traceFaceMap hsub) := by
    subst K
    subst K'
    exact traceFaceMap_injective_of_split (d.edgeTrace_isCompact _)
      (d.tracePart_isCompact _ _) (d.tracePart_isCompact _ _) hST hST' hS
  exact htransport _ _ hAll.symm hTrace.symm _

theorem bridgeIncident_le_one [Finite V] {a b : V} (h : G.Adj a b) (he : G.IsBridge s(a,b))
    {f g : TraceFace (d.trace G.edgeSet)}
    (hf : TraceIncident (d.openEdgeTrace s(a,b)) f)
    (hg : TraceIncident (d.openEdgeTrace s(a,b)) g) : f = g := by
  apply d.bridgeFaceMap_injective le_rfl h he
  apply traceIncident_same_parent (d.trace_mono sdiff_subset)
    (d.trace_isCompact (toFinite _)).isClosed
    (d.openEdgeTrace_isPreconnected h) ?_ hf hg
  exact Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove G.edgeSet s(a,b))

end SimpleGraph.PlaneDrawing
