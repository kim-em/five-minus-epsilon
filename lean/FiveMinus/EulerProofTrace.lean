module

public import FiveMinus.Drawing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Topology.JordanCurve.Path
public import TauCeti.Topology.Path.Basic

@[expose] public section

/-! The complex traces of the vertices, edges and simple walks of a plane drawing. -/

noncomputable section
open Set Function

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (d : PlaneDrawing G)

def complexPos (v : V) : ℂ := Complex.equivRealProdCLM.symm (d.pos v)

theorem complexPos_injective : Injective d.complexPos :=
  Complex.equivRealProdCLM.symm.injective.comp d.pos.injective

def complexArc {a b : V} (h : G.Adj a b) : _root_.Path (d.complexPos a) (d.complexPos b) :=
  (d.arc h).map Complex.equivRealProdCLM.symm.continuous

theorem complexArc_injective {a b : V} (h : G.Adj a b) : Injective (d.complexArc h) :=
  Complex.equivRealProdCLM.symm.injective.comp (d.simple h)

theorem complexArc_reverse {a b : V} (h : G.Adj a b) :
    d.complexArc h.symm = (d.complexArc h).symm := by
  change (d.arc h.symm).map _ = ((d.arc h).map _).symm
  rw [d.reverse h]
  rfl

def edgeTrace (e : Sym2 V) : Set ℂ :=
  {z | ∃ (a b : V) (h : G.Adj a b), s(a,b) = e ∧ z ∈ range (d.complexArc h)}

theorem edgeTrace_mk {a b : V} (h : G.Adj a b) :
    d.edgeTrace s(a,b) = range (d.complexArc h) := by
  ext z
  constructor
  · rintro ⟨u, v, huv, he, hz⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · rwa [d.complexArc_reverse h.symm, Path.symm_range]
  · intro hz
    exact ⟨a, b, h, rfl, hz⟩

theorem edgeTrace_isCompact (e : Sym2 V) : IsCompact (d.edgeTrace e) := by
  rcases e with ⟨a, b⟩
  by_cases h : G.Adj a b
  · rw [d.edgeTrace_mk h]
    exact isCompact_range (d.complexArc h).continuous
  · have he : d.edgeTrace s(a,b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨u, v, huv, he, _⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h huv
      · exact h huv.symm
    rw [he]
    exact isCompact_empty

theorem complexArc_of_vertex {a b v : V} (h : G.Adj a b)
    (hz : d.complexPos v ∈ range (d.complexArc h)) : v = a ∨ v = b := by
  obtain ⟨t, ht⟩ := hz
  by_cases h₀ : t = 0
  · left
    exact d.complexPos_injective (ht.symm.trans (h₀ ▸ (d.complexArc h).source))
  by_cases h₁ : t = 1
  · right
    exact d.complexPos_injective (ht.symm.trans (h₁ ▸ (d.complexArc h).target))
  · exact False.elim (d.clear h t h₀ h₁ v (Complex.equivRealProdCLM.symm.injective ht))

theorem edgeTrace_inter_subset_vertices {e f : Sym2 V} (hef : e ≠ f) :
    d.edgeTrace e ∩ d.edgeTrace f ⊆ range d.complexPos := by
  rintro z ⟨⟨a, b, hab, rfl, s, rfl⟩, c, w, hcw, rfl, t, ht⟩
  by_cases hs₀ : s = 0
  · exact ⟨a, hs₀ ▸ (d.complexArc hab).source.symm⟩
  by_cases hs₁ : s = 1
  · exact ⟨b, hs₁ ▸ (d.complexArc hab).target.symm⟩
  have hor := d.disjoint hab hcw s t hs₀ hs₁ (Complex.equivRealProdCLM.symm.injective ht.symm)
  exact False.elim (hef (Sym2.eq_iff.mpr hor))

def walkPath {a b : V} : G.Walk a b → _root_.Path (d.complexPos a) (d.complexPos b)
  | .nil => Path.refl _
  | .cons h .nil => d.complexArc h
  | .cons h (.cons k w) => (d.complexArc h).trans (walkPath (.cons k w))

theorem walkPath_cons_range {a b c : V} (h : G.Adj a b) (w : G.Walk b c) :
    range (d.walkPath (.cons h w)) = d.edgeTrace s(a,b) ∪ range (d.walkPath w) := by
  rw [d.edgeTrace_mk h]
  cases w with
  | nil =>
    rw [walkPath, walkPath, Path.refl_range]
    have hb : d.complexPos b ∈ range (d.complexArc h) := ⟨1, (d.complexArc h).target⟩
    exact (union_eq_left.mpr (singleton_subset_iff.mpr hb)).symm
  | cons k w => exact Path.trans_range _ _

theorem mem_walkPath_range {a b : V} (w : G.Walk a b) {z : ℂ} :
    z ∈ range (d.walkPath w) ↔
      (∃ v ∈ w.support, d.complexPos v = z) ∨ ∃ e ∈ w.edges, z ∈ d.edgeTrace e := by
  induction w with
  | nil => simp [walkPath, eq_comm]
  | @cons a b c h w ih =>
    rw [d.walkPath_cons_range, mem_union, ih]
    simp only [Walk.support_cons, Walk.edges_cons, List.mem_cons]
    constructor
    · rintro (he | hv | ⟨e, he, hze⟩)
      · exact .inr ⟨s(a,b), .inl rfl, he⟩
      · obtain ⟨v, hv, hvz⟩ := hv
        exact .inl ⟨v, .inr hv, hvz⟩
      · exact .inr ⟨e, .inr he, hze⟩
    · rintro (⟨v, rfl | hv, rfl⟩ | ⟨e, rfl | he, hze⟩)
      · rw [d.edgeTrace_mk h]
        exact .inl ⟨0, (d.complexArc h).source⟩
      · exact .inr (.inl ⟨v, hv, rfl⟩)
      · exact .inl hze
      · exact .inr (.inr ⟨e, he, hze⟩)

theorem complexPos_mem_walkPath {a b v : V} {w : G.Walk a b}
    (hv : d.complexPos v ∈ range (d.walkPath w)) : v ∈ w.support := by
  rcases (d.mem_walkPath_range w).mp hv with h | ⟨e, he, a, b, hab, rfl, hz⟩
  · obtain ⟨u, hu, huv⟩ := h
    exact d.complexPos_injective huv ▸ hu
  · rcases d.complexArc_of_vertex hab hz with h | h
    · exact h ▸ w.fst_mem_support_of_mem_edges he
    · exact h ▸ w.snd_mem_support_of_mem_edges he

theorem walkPath_injective {a b : V} (w : G.Walk a b) (hw : w.IsPath) (hab : a ≠ b) :
    Injective (d.walkPath w) := by
  induction w with
  | nil => exact (hab rfl).elim
  | @cons a b c h w ih =>
    cases w with
    | nil => exact d.complexArc_injective h
    | cons h' w =>
      have hw' : (Walk.cons h' w).IsPath := by
        simpa [Walk.isPath_def] using (List.nodup_cons.mp hw.support_nodup).2
      have hbc : b ≠ c := by
        have hnodup := hw'.support_nodup
        intro he
        exact (List.nodup_cons.mp hnodup).1 (he ▸ Walk.end_mem_support w)
      have hmeet : range (d.complexArc h) ∩ range (d.walkPath (Walk.cons h' w)) =
          {d.complexPos b} := by
        refine Subset.antisymm ?_ ?_
        · rintro z ⟨hz, hz'⟩
          have hr : z ∈ range d.complexPos := by
            rcases (d.mem_walkPath_range _).mp hz' with ⟨v, _, rfl⟩ | ⟨e, he, hze⟩
            · exact mem_range_self v
            · have he' : s(a,b) ≠ e := by
                rintro rfl
                exact (Walk.isTrail_cons h _ |>.mp hw.isTrail).2 he
              exact d.edgeTrace_inter_subset_vertices he' ⟨d.edgeTrace_mk h ▸ hz, hze⟩
          obtain ⟨v, rfl⟩ := hr
          rcases d.complexArc_of_vertex h hz with rfl | rfl
          · exact ((List.nodup_cons.mp hw.support_nodup).1 (d.complexPos_mem_walkPath hz')).elim
          · rfl
        · rintro z rfl
          exact ⟨⟨1, (d.complexArc h).target⟩, ⟨0, (d.walkPath _).source⟩⟩
      exact Path.injective_trans (d.complexArc_injective h) (ih hw' hbc) hmeet

def openEdgeTrace (e : Sym2 V) : Set ℂ := d.edgeTrace e \ range d.complexPos

theorem openEdgeTrace_mk {a b : V} (h : G.Adj a b) :
    d.openEdgeTrace s(a,b) = d.complexArc h '' Ioo 0 1 := by
  rw [_root_.Path.image_Ioo_eq_range_sdiff_endpoints (d.complexArc_injective h)]
  rw [openEdgeTrace, d.edgeTrace_mk h]
  ext z
  constructor
  · rintro ⟨hz, hv⟩
    exact ⟨hz, fun h => hv (by
      rcases h with rfl | rfl
      · exact mem_range_self a
      · exact mem_range_self b)⟩
  · rintro ⟨hz, he⟩
    refine ⟨hz, ?_⟩
    rintro ⟨v, rfl⟩
    exact he (by
      rcases d.complexArc_of_vertex h hz with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ rfl)

theorem openEdgeTrace_isPreconnected {a b : V} (h : G.Adj a b) :
    IsPreconnected (d.openEdgeTrace s(a,b)) := by
  rw [d.openEdgeTrace_mk h]
  exact isPreconnected_Ioo.image _ (d.complexArc h).continuous.continuousOn

theorem openEdgeTrace_nonempty {a b : V} (h : G.Adj a b) :
    (d.openEdgeTrace s(a,b)).Nonempty := by
  rw [d.openEdgeTrace_mk h]
  exact (nonempty_Ioo.mpr zero_lt_one).image _

theorem edgeTrace_inter_subsingleton {e f : Sym2 V} (hef : e ≠ f) :
    (d.edgeTrace e ∩ d.edgeTrace f).Subsingleton := by
  intro x hx y hy
  obtain ⟨a, b, hab, rfl, hx₁⟩ := hx.1
  obtain ⟨c, w, hcw, rfl, hx₂⟩ := hx.2
  obtain ⟨v, hv⟩ := d.edgeTrace_inter_subset_vertices hef hx
  obtain ⟨u, hu⟩ := d.edgeTrace_inter_subset_vertices hef hy
  rw [← hv] at hx₁ hx₂
  have hv₁ := d.complexArc_of_vertex hab hx₁
  have hv₂ := d.complexArc_of_vertex hcw hx₂
  have hu₁ := d.complexArc_of_vertex hab (show d.complexPos u ∈ range (d.complexArc hab) by
    rw [← d.edgeTrace_mk hab, hu]
    exact hy.1)
  have hu₂ := d.complexArc_of_vertex hcw (show d.complexPos u ∈ range (d.complexArc hcw) by
    rw [← d.edgeTrace_mk hcw, hu]
    exact hy.2)
  rw [← hv, ← hu]
  congr 1
  by_contra h
  apply hef
  rw [Sym2.eq_iff]
  grind only [Adj.ne]

def trace (S : Set (Sym2 V)) : Set ℂ :=
  range d.complexPos ∪ ⋃ e ∈ S, d.edgeTrace e

theorem mem_trace {S : Set (Sym2 V)} {z : ℂ} :
    z ∈ d.trace S ↔ z ∈ range d.complexPos ∨ ∃ e ∈ S, z ∈ d.edgeTrace e := by
  simp only [trace, mem_union, mem_iUnion, exists_prop]

theorem trace_mono : Monotone d.trace := by
  intro S T h z hz
  rcases d.mem_trace.mp hz with hv | ⟨e, he, hze⟩
  · exact d.mem_trace.mpr (.inl hv)
  · exact d.mem_trace.mpr (.inr ⟨e, h he, hze⟩)

theorem trace_isCompact [Finite V] {S : Set (Sym2 V)} (hS : S.Finite) :
    IsCompact (d.trace S) :=
  (finite_range _).isCompact.union (hS.isCompact_biUnion fun e _ => d.edgeTrace_isCompact e)

theorem trace_remove_union {S : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ S) :
    d.trace (S \ {e}) ∪ d.edgeTrace e = d.trace S := by
  ext z
  simp only [mem_union, d.mem_trace, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ((hv | ⟨f, ⟨hf, hfne⟩, hz⟩) | hz)
    · exact .inl hv
    · exact .inr ⟨f, hf, hz⟩
    · exact .inr ⟨e, he, hz⟩
  · rintro (hv | ⟨f, hf, hz⟩)
    · exact .inl (.inl hv)
    · by_cases h : f = e
      · exact .inr (h ▸ hz)
      · exact .inl (.inr ⟨f, ⟨hf, h⟩, hz⟩)

theorem openEdgeTrace_disjoint_remove (S : Set (Sym2 V)) (e : Sym2 V) :
    Disjoint (d.openEdgeTrace e) (d.trace (S \ {e})) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz, hv⟩ hz'
  rcases d.mem_trace.mp hz' with h | ⟨f, ⟨hf, hfe⟩, hzf⟩
  · exact hv h
  · exact hv (d.edgeTrace_inter_subset_vertices hfe ⟨hzf, hz⟩)

theorem trace_sdiff_remove {S : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ S) :
    d.trace S \ d.trace (S \ {e}) = d.openEdgeTrace e := by
  ext z
  constructor
  · rintro ⟨hz, hT⟩
    rw [← d.trace_remove_union he] at hz
    exact ⟨hz.resolve_left hT, fun hv => hT (d.mem_trace.mpr (.inl hv))⟩
  · intro hz
    exact ⟨d.mem_trace.mpr (.inr ⟨e, he, hz.1⟩),
      Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove S e) hz⟩

theorem walkPath_range_subset_trace {S : Set (Sym2 V)} {a b : V}
    {w : G.Walk a b} (hw : ∀ e ∈ w.edges, e ∈ S) : range (d.walkPath w) ⊆ d.trace S := by
  intro z hz
  apply d.mem_trace.mpr
  rcases (d.mem_walkPath_range w).mp hz with ⟨v, _, hv⟩ | ⟨e, he, hz⟩
  · exact .inl ⟨v, hv⟩
  · exact .inr ⟨e, hw e he, hz⟩

/-- An edge and an alternate simple walk between its endpoints trace a Jordan curve. -/
theorem jordanCurve_of_walk {S : Set (Sym2 V)} {a b : V} (h : G.Adj a b)
    (he : s(a,b) ∈ S) (w : G.Walk a b) (hw : w.IsPath)
    (hwe : ∀ e ∈ w.edges, e ∈ S \ {s(a,b)}) :
    ∃ J : Set ℂ, TauCeti.IsJordanCurve J ∧
      J ∪ d.trace (S \ {s(a,b)}) = d.trace S ∧
      J ∩ d.trace (S \ {s(a,b)}) = range (d.walkPath w) ∧
      d.openEdgeTrace s(a,b) ⊆ J := by
  let T := d.trace (S \ {s(a,b)})
  let W := range (d.walkPath w)
  have hWT : W ⊆ T := d.walkPath_range_subset_trace hwe
  have hEnds : {d.complexPos a, d.complexPos b} ⊆ W := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨0, (d.walkPath w).source⟩
    · exact ⟨1, (d.walkPath w).target⟩
  have hVertices : d.edgeTrace s(a,b) ∩ T ⊆ {d.complexPos a, d.complexPos b} := by
    rintro z ⟨hz, ht⟩
    have hv : z ∈ range d.complexPos := by
      by_contra hv
      exact (Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove S s(a,b))) ⟨hz, hv⟩ ht
    obtain ⟨v, rfl⟩ := hv
    rw [d.edgeTrace_mk h] at hz
    rcases d.complexArc_of_vertex h hz with rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
  have hInter : range (d.complexArc h) ∩ W = {d.complexPos a, d.complexPos b} := by
    rw [← d.edgeTrace_mk h]
    apply Subset.antisymm
    · intro z hz
      exact hVertices ⟨hz.1, hWT hz.2⟩
    intro z hz
    refine ⟨?_, hEnds hz⟩
    rw [d.edgeTrace_mk h]
    rcases hz with rfl | rfl
    · exact ⟨0, (d.complexArc h).source⟩
    · exact ⟨1, (d.complexArc h).target⟩
  have hJ : TauCeti.IsJordanCurve (d.edgeTrace s(a,b) ∪ W) := by
    rw [d.edgeTrace_mk h]
    exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair (d.complexArc_injective h)
      (d.walkPath_injective w hw h.ne) hInter
  refine ⟨d.edgeTrace s(a,b) ∪ W, hJ, ?_, ?_, fun z hz => .inl hz.1⟩
  · rw [union_assoc, union_eq_right.mpr hWT, union_comm]
    exact d.trace_remove_union he
  · rw [union_inter_distrib_right, inter_eq_left.mpr hWT, union_eq_right]
    exact hVertices.trans hEnds

theorem jordanCurve_of_not_isBridge {H : SimpleGraph V} (hHG : H ≤ G)
    {a b : V} (h : H.Adj a b) (hb : ¬H.IsBridge s(a,b)) :
    ∃ J : Set ℂ, TauCeti.IsJordanCurve J ∧
      J ∪ d.trace (H.edgeSet \ {s(a,b)}) = d.trace H.edgeSet ∧
      IsPreconnected (J ∩ d.trace (H.edgeSet \ {s(a,b)})) ∧
      d.openEdgeTrace s(a,b) ⊆ J := by
  classical
  have hreach : (H.deleteEdges {s(a,b)}).Reachable a b :=
    not_not.mp (isBridge_iff.not.mp hb)
  obtain ⟨p⟩ := hreach
  let w := (p.toPath : (H.deleteEdges {s(a,b)}).Walk a b).mapLe
    ((deleteEdges_le _).trans hHG)
  have hw : w.IsPath := (p.toPath.property).mapLe _
  have hwe : ∀ e ∈ w.edges, e ∈ H.edgeSet \ {s(a,b)} := by
    intro e he
    rw [Walk.edges_mapLe_eq_edges] at he
    exact edgeSet_deleteEdges _ ▸ (p.toPath : (H.deleteEdges {s(a,b)}).Walk a b).edges_subset_edgeSet he
  obtain ⟨J, hJ, hJunion, hJinter, hE⟩ := d.jordanCurve_of_walk (hHG h)
    (show s(a,b) ∈ H.edgeSet from h) w hw hwe
  exact ⟨J, hJ, hJunion, hJinter ▸ isPreconnected_range (d.walkPath w).continuous, hE⟩

end SimpleGraph.PlaneDrawing
