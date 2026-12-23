module

public import FiveMinus.EulerProofIncidence

@[expose] public section

/-! Three boundary vertices force a triangular face in a simple plane drawing. -/

noncomputable section
open Set Function FiveMinus

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} [Finite V] {G : SimpleGraph V} (d : PlaneDrawing G)

/-- The graph vertices in the frontier of a face. -/
def boundaryVertices (f : TraceFace (d.trace G.edgeSet)) : Set V :=
  {v | d.complexPos v ∈ closure f.carrierIn}

/-- The undirected graph edges incident to a face. -/
abbrev IncidentEdge (f : TraceFace (d.trace G.edgeSet)) :=
  {e : G.edgeSet // TraceIncident (d.openEdgeTrace e.val) f}

theorem boundaryVertices_of_incident {f : TraceFace (d.trace G.edgeSet)}
    {a b : V} (h : G.Adj a b) (hf : TraceIncident (d.openEdgeTrace s(a,b)) f) :
    a ∈ d.boundaryVertices f ∧ b ∈ d.boundaryVertices f := by
  have hfront := d.edgeTrace_subset_frontier_of_incident h hf
  rw [d.edgeTrace_mk h] at hfront
  exact ⟨frontier_subset_closure (hfront ⟨0, (d.complexArc h).source⟩),
    frontier_subset_closure (hfront ⟨1, (d.complexArc h).target⟩)⟩

private abbrev CompleteBoundary (f : TraceFace (d.trace G.edgeSet)) :=
  (⊤ : SimpleGraph (d.boundaryVertices f)).edgeSet

private theorem exists_completeBoundary_edge (f : TraceFace (d.trace G.edgeSet))
    (e : d.IncidentEdge f) :
    ∃ ef : d.CompleteBoundary f, Sym2.map Subtype.val ef.val = e.val.val := by
  rcases e with ⟨⟨⟨a, b⟩, he⟩, hf⟩
  have h : G.Adj a b := he
  obtain ⟨ha, hb⟩ := d.boundaryVertices_of_incident h hf
  let a' : d.boundaryVertices f := ⟨a, ha⟩
  let b' : d.boundaryVertices f := ⟨b, hb⟩
  have hab : a' ≠ b' := fun eq => h.ne (congrArg Subtype.val eq)
  exact ⟨⟨s(a',b'), hab⟩, rfl⟩

private def completeBoundary_edge (f : TraceFace (d.trace G.edgeSet))
    (e : d.IncidentEdge f) : d.CompleteBoundary f :=
  (d.exists_completeBoundary_edge f e).choose

private theorem completeBoundary_edge_map (f : TraceFace (d.trace G.edgeSet))
    (e : d.IncidentEdge f) : Sym2.map Subtype.val (d.completeBoundary_edge f e).val = e.val.val :=
  (d.exists_completeBoundary_edge f e).choose_spec

private theorem completeBoundary_edge_injective (f : TraceFace (d.trace G.edgeSet)) :
    Injective (d.completeBoundary_edge f) := by
  intro e e' he
  apply Subtype.ext
  apply Subtype.ext
  rw [← d.completeBoundary_edge_map f e, ← d.completeBoundary_edge_map f e', he]

private theorem completeBoundary_card (f : TraceFace (d.trace G.edgeSet)) :
    Nat.card (d.CompleteBoundary f) = (d.boundaryVertices f).ncard.choose 2 := by
  classical
  let _ := Fintype.ofFinite (d.boundaryVertices f)
  rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem cardinalities_of_boundary_at_most_three (hm : 3 ≤ G.edgeSet.ncard)
    (f : TraceFace (d.trace G.edgeSet)) (hf : (d.boundaryVertices f).ncard ≤ 3) :
    (d.boundaryVertices f).ncard = 3 ∧ Nat.card (d.IncidentEdge f) = 3 := by
  have h₁ : 3 ≤ Nat.card (d.IncidentEdge f) := by
    change 3 ≤ Nat.card ↥{e : G.edgeSet | TraceIncident (d.openEdgeTrace e.val) f}
    rw [Nat.card_coe_set_eq]
    exact d.every_face_has_three_edges hm f
  have h₂ := Nat.card_le_card_of_injective _ (d.completeBoundary_edge_injective f)
  rw [d.completeBoundary_card] at h₂
  have h₃ : (d.boundaryVertices f).ncard = 3 := by
    by_contra hn
    have hle : (d.boundaryVertices f).ncard ≤ 2 := by omega
    have hchoose : (d.boundaryVertices f).ncard.choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 hle
    exact (by decide : ¬3 ≤ (2 : ℕ).choose 2) (h₁.trans (h₂.trans hchoose))
  rw [h₃] at h₂
  exact ⟨h₃, le_antisymm (h₂.trans (by decide)) h₁⟩

theorem boundary_card_eq_three (hm : 3 ≤ G.edgeSet.ncard)
    (f : TraceFace (d.trace G.edgeSet)) (hf : (d.boundaryVertices f).ncard ≤ 3) :
    (d.boundaryVertices f).ncard = 3 :=
  (d.cardinalities_of_boundary_at_most_three hm f hf).1

theorem incident_card_eq_three (hm : 3 ≤ G.edgeSet.ncard)
    (f : TraceFace (d.trace G.edgeSet)) (hf : (d.boundaryVertices f).ncard ≤ 3) :
    Nat.card (d.IncidentEdge f) = 3 :=
  (d.cardinalities_of_boundary_at_most_three hm f hf).2

/-- Every pair of distinct boundary vertices belongs to the face's three incident edges. -/
theorem incident_of_boundaryVertices (hm : 3 ≤ G.edgeSet.ncard)
    {f : TraceFace (d.trace G.edgeSet)} (hf : (d.boundaryVertices f).ncard ≤ 3)
    {a b : V} (ha : a ∈ d.boundaryVertices f) (hb : b ∈ d.boundaryVertices f) (hab : a ≠ b) :
    G.Adj a b ∧ TraceIncident (d.openEdgeTrace s(a,b)) f := by
  classical
  have hcard : Nat.card (d.IncidentEdge f) = Nat.card (d.CompleteBoundary f) := by
    rw [d.incident_card_eq_three hm f hf, d.completeBoundary_card, d.boundary_card_eq_three hm f hf]
    decide
  let _ := Fintype.ofFinite (d.IncidentEdge f)
  let _ := Fintype.ofFinite (d.CompleteBoundary f)
  have hmapping : Surjective (d.completeBoundary_edge f) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨d.completeBoundary_edge_injective f, by simpa only [Nat.card_eq_fintype_card] using hcard⟩ |>.2
  let a' : d.boundaryVertices f := ⟨a, ha⟩
  let b' : d.boundaryVertices f := ⟨b, hb⟩
  have hab' : a' ≠ b' := fun eq => hab (congrArg Subtype.val eq)
  obtain ⟨e, he⟩ := hmapping ⟨s(a',b'), hab'⟩
  have hEq := d.completeBoundary_edge_map f e
  rw [he] at hEq
  change s(a,b) = e.val.val at hEq
  have heG : s(a,b) ∈ G.edgeSet := hEq.symm ▸ e.val.property
  exact ⟨heG, hEq.symm ▸ e.property⟩

/-- A bridge cannot be on a triangular face. -/
theorem not_isBridge_of_face_bound (hm : 3 ≤ G.edgeSet.ncard)
    (hbound : ∀ f : TraceFace (d.trace G.edgeSet), (d.boundaryVertices f).ncard ≤ 3)
    {a b : V} (h : G.Adj a b) : ¬G.IsBridge s(a,b) := by
  obtain ⟨p, hp⟩ := d.openEdgeTrace_nonempty h
  obtain ⟨f, hpf⟩ := d.exists_traceFace_closure p
  have hf : TraceIncident (d.openEdgeTrace s(a,b)) f := ⟨p, hp, hpf⟩
  obtain ⟨ha, hb⟩ := d.boundaryVertices_of_incident h hf
  have hcard := d.boundary_card_eq_three hm f (hbound f)
  have hex : ∃ c ∈ d.boundaryVertices f, c ≠ a ∧ c ≠ b := by
    by_contra! hn
    have hsub : d.boundaryVertices f ⊆ {a, b} := fun c hc => by
      by_cases hca : c = a
      · exact Or.inl hca
      · exact Or.inr (hn c hc hca)
    have hle := Set.ncard_le_ncard hsub (toFinite {a, b})
    rw [Set.ncard_pair h.ne] at hle
    omega
  obtain ⟨c, hc, hca, hcb⟩ := hex
  have hac := (d.incident_of_boundaryVertices hm (hbound f) ha hc hca.symm).1
  have hcb' := (d.incident_of_boundaryVertices hm (hbound f) hc hb hcb).1
  have h₁ : (G.deleteEdges {s(a,b)}).Adj a c := deleteEdges_adj.mpr ⟨hac, by
    simp [h.ne, hcb]⟩
  have h₂ : (G.deleteEdges {s(a,b)}).Adj c b := deleteEdges_adj.mpr ⟨hcb', by
    simp [hca, hcb]⟩
  exact fun hBridge => hBridge (h₁.reachable.trans h₂.reachable)

/-- If every face has at most three boundary vertices, the edge-face incidence count
is saturated. -/
theorem face_edge_saturation_of_face_bound (hm : 3 ≤ G.edgeSet.ncard)
    (hbound : ∀ f : TraceFace (d.trace G.edgeSet), (d.boundaryVertices f).ncard ≤ 3) :
    Nat.card (TraceFace (d.trace G.edgeSet)) * 3 = G.edgeSet.ncard * 2 := by
  classical
  let F := TraceFace (d.trace G.edgeSet)
  have : Finite F := d.finite_traceFaces
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite G.edgeSet
  let P (f : F) (e : G.edgeSet) := TraceIncident (d.openEdgeTrace e.val) f
  have hEdge (e : G.edgeSet) : Nat.card {f : F // P f e} = 2 := by
    have hle := (d.incident_le_two e).2
    have : Finite {f : F // P f e} := (d.incident_le_two e).1
    rcases e with ⟨⟨a,b⟩, he⟩
    have h : G.Adj a b := he
    obtain ⟨f, g, hfg, hf, hg⟩ :=
      d.exists_distinct_incident_faces_of_not_isBridge h (d.not_isBridge_of_face_bound hm hbound h)
    have hlt : 1 < Nat.card {f : F // P f ⟨s(a,b), he⟩} :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨⟨f, hf⟩, ⟨g, hg⟩, fun eq => hfg (congrArg Subtype.val eq)⟩⟩
    exact le_antisymm hle hlt
  let σ : (Σ f : F, {e : G.edgeSet // P f e}) ≃ (Σ e : G.edgeSet, {f : F // P f e}) :=
    ⟨fun ⟨f,e,h⟩ => ⟨e,f,h⟩, fun ⟨e,f,h⟩ => ⟨f,e,h⟩, fun _ => rfl, fun _ => rfl⟩
  have heq : ∑ f : F, Nat.card {e : G.edgeSet // P f e} =
      ∑ e : G.edgeSet, Nat.card {f : F // P f e} := by
    rw [← Nat.card_sigma, ← Nat.card_sigma]
    exact Nat.card_congr σ
  simp only [show ∀ f : F, Nat.card {e : G.edgeSet // P f e} = 3 from
    fun f => d.incident_card_eq_three hm f (hbound f), hEdge, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at heq
  exact heq

end SimpleGraph.PlaneDrawing
