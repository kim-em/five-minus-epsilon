module

public import FiveMinus.EulerProofFrontier

@[expose] public section

/-! The two faces incident to a cycle edge and equality in face incidence counting. -/

noncomputable section
open Set Function

namespace FiveMinus

private theorem exists_incident_face_on_side {J T E : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hT : IsCompact T) (hJT : IsPreconnected (J ∩ T)) {p : ℂ} (hp : p ∈ E)
    (hpJ : p ∈ J) (hpT : p ∉ T) (g : TraceFace J) :
    ∃ f : TraceFace (J ∪ T), TraceIncident E f ∧ traceFaceMap subset_union_left f = g := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe g
  let U := connectedComponentIn Tᶜ p
  have hU : IsOpen U := hT.isClosed.isOpen_compl.connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn hpT
  have hpcl := hJ.subset_closure_connectedComponentIn z.property hpJ
  obtain ⟨x, hxU, hxJ⟩ := mem_closure_iff.mp hpcl U hU hpU
  have hx : x ∈ (J ∪ T)ᶜ := by
    rw [compl_union]
    exact ⟨connectedComponentIn_subset _ _ hxJ, connectedComponentIn_subset _ _ hxU⟩
  let f : TraceFace (J ∪ T) := ConnectedComponents.mk ⟨x, hx⟩
  refine ⟨f, ⟨p, hp, mem_closure_iff.mpr ?_⟩, ?_⟩
  · intro W hW hpW
    obtain ⟨y, ⟨hyW, hyU⟩, hyJ⟩ := mem_closure_iff.mp hpcl (W ∩ U) (hW.inter hU) ⟨hpW, hpU⟩
    refine ⟨y, hyW, ?_⟩
    rw [ConnectedComponents.carrierIn_mk]
    exact TauCeti.janiszewski hJ.isClosed hT.isClosed hJ.isCompact.isBounded hT.isBounded hJT
      (connectedComponentIn_eq hxJ ▸ hyJ) (connectedComponentIn_eq hxU ▸ hyU)
  · exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hxJ

/-- An exposed point of a Jordan curve is incident to two distinct faces of the union. -/
theorem exists_distinct_traceIncident_of_jordan {J T E : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hT : IsCompact T) (hJT : IsPreconnected (J ∩ T))
    (hE : E.Nonempty) (hEJ : E ⊆ J) (hET : E ⊆ Tᶜ) :
    ∃ f g : TraceFace (J ∪ T), f ≠ g ∧ TraceIncident E f ∧ TraceIncident E g := by
  obtain ⟨p, hp⟩ := hE
  obtain ⟨j, k, hjk, _⟩ := Nat.card_eq_two_iff.mp hJ.natCard_connectedComponents_compl_eq_two
  obtain ⟨f, hf, hfJ⟩ := exists_incident_face_on_side hJ hT hJT hp (hEJ hp) (hET hp) j
  obtain ⟨g, hg, hgJ⟩ := exists_incident_face_on_side hJ hT hJT hp (hEJ hp) (hET hp) k
  exact ⟨f, g, fun he => hjk (hfJ.symm.trans (he ▸ hgJ)), hf, hg⟩

/-- In a finite relation, equality between a uniform lower bound for the row sums and a
uniform upper bound for the column sums forces equality in every row and column. -/
theorem saturated_incidence {A B : Type*} [Finite A] [Finite B] (P : A → B → Prop)
    {l u : ℕ} (ha : ∀ a, l ≤ Nat.card {b : B // P a b})
    (hb : ∀ b, Nat.card {a : A // P a b} ≤ u)
    (hsat : Nat.card A * l = Nat.card B * u) :
    (∀ a, Nat.card {b : B // P a b} = l) ∧ (∀ b, Nat.card {a : A // P a b} = u) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let σ : (Σ a : A, {b : B // P a b}) ≃ (Σ b : B, {a : A // P a b}) :=
    ⟨fun ⟨a, b, h⟩ => ⟨b, a, h⟩, fun ⟨b, a, h⟩ => ⟨a, b, h⟩, fun _ => rfl, fun _ => rfl⟩
  have he : ∑ a : A, Nat.card {b : B // P a b} = ∑ b : B, Nat.card {a : A // P a b} := by
    rw [← Nat.card_sigma, ← Nat.card_sigma]
    exact Nat.card_congr σ
  have hconst : ∑ _ : A, l = ∑ _ : B, u := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      ← Nat.card_eq_fintype_card] using hsat
  have hleA := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ha a)
  have hleB := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hb b)
  constructor
  · intro a
    apply le_antisymm _ (ha a)
    by_contra! h
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun a _ => ha a) ⟨a, Finset.mem_univ _, h⟩
    omega
  · intro b
    apply le_antisymm (hb b)
    by_contra! h
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => hb b) ⟨b, Finset.mem_univ _, h⟩
    omega

end FiveMinus

namespace SimpleGraph.PlaneDrawing
open FiveMinus

variable {V : Type*} [Finite V] {G : SimpleGraph V} (d : PlaneDrawing G)

/-- An edge on a graph cycle has two distinct incident faces. -/
theorem exists_distinct_incident_faces_of_not_isBridge {a b : V} (h : G.Adj a b)
    (hb : ¬G.IsBridge s(a,b)) :
    ∃ f g : TraceFace (d.trace G.edgeSet), f ≠ g ∧
      TraceIncident (d.openEdgeTrace s(a,b)) f ∧ TraceIncident (d.openEdgeTrace s(a,b)) g := by
  obtain ⟨J, hJ, hUnion, hInter, hE⟩ := d.jordanCurve_of_not_isBridge le_rfl h hb
  rw [← hUnion]
  exact exists_distinct_traceIncident_of_jordan hJ (d.trace_isCompact (toFinite _)) hInter
    (d.openEdgeTrace_nonempty h) hE
    (Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove G.edgeSet s(a,b)))

/-- When the face incidence count is saturated, every face is incident to three edges
and every edge to two faces. -/
theorem face_edge_card_of_saturation (hm : 3 ≤ G.edgeSet.ncard)
    (hsat : Nat.card (TraceFace (d.trace G.edgeSet)) * 3 = G.edgeSet.ncard * 2) :
    (∀ f : TraceFace (d.trace G.edgeSet),
      {e : G.edgeSet | TraceIncident (d.openEdgeTrace e.val) f}.ncard = 3) ∧
    (∀ e : G.edgeSet,
      Nat.card {f : TraceFace (d.trace G.edgeSet) // TraceIncident (d.openEdgeTrace e.val) f} = 2) := by
  have : Finite (TraceFace (d.trace G.edgeSet)) := d.finite_traceFaces
  let P (f : TraceFace (d.trace G.edgeSet)) (e : G.edgeSet) := TraceIncident (d.openEdgeTrace e.val) f
  have ha (f : TraceFace (d.trace G.edgeSet)) : 3 ≤ Nat.card {e : G.edgeSet // P f e} := by
    change 3 ≤ Nat.card ↥{e : G.edgeSet | P f e}
    rw [Nat.card_coe_set_eq]
    exact d.every_face_has_three_edges hm f
  have hb (e : G.edgeSet) : Nat.card {f : TraceFace (d.trace G.edgeSet) // P f e} ≤ 2 :=
    (d.incident_le_two e).2
  rw [← Nat.card_coe_set_eq] at hsat
  obtain ⟨h₁, h₂⟩ := saturated_incidence P ha hb hsat
  refine ⟨fun f => ?_, h₂⟩
  rw [← Nat.card_coe_set_eq]
  exact h₁ f

end SimpleGraph.PlaneDrawing
