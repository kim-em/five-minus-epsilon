module

public import FiveMinus.TriangulationAngles
public import FiveMinus.TriangulationRestriction
public import FiveMinus.EulerProofConnected
public import FiveMinus.EulerProofIncidence
public import FiveMinus.EulerProofExact

public import FiveMinus.TriangulationOrientation
public import FiveMinus.EulerProofTriangles

@[expose] public section

/-! A maximal planar graph gives a spherical rotation with triangular faces. -/

noncomputable section

namespace FiveMinus.PlaneMap.RadialDrawing

open Function Set SimpleGraph
open scoped Classical BigOperators

universe u

variable {V : Type u} {G : SimpleGraph V} (A : RadialDrawing G)

theorem radialAt (v : V) : A.drawing.RadialAt v (A.radius v) A.port :=
  ⟨A.radius_pos v, fun e he => by simpa only [he] using A.port_dist e, fun z hz => A.trace_ball v hz⟩

abbrev Faces := TraceFace (A.drawing.trace G.edgeSet)

section Finite

variable [Fintype V]

def boundaryVerts (f : A.Faces) : Finset V :=
  Finset.univ.filter fun v => A.drawing.complexPos v ∈ closure f.carrierIn

@[simp] theorem mem_boundaryVerts {f : A.Faces} {v : V} :
    v ∈ A.boundaryVerts f ↔ A.drawing.complexPos v ∈ closure f.carrierIn := by simp [boundaryVerts]

theorem boundaryVerts_clique (hm : Maximal IsPlanar G) {f : A.Faces} {a b : V}
    (ha : a ∈ A.boundaryVerts f) (hb : b ∈ A.boundaryVerts f) (hne : a ≠ b) : G.Adj a b :=
  A.drawing.adj_of_radial_boundary_of_maximal hm hne (A.radialAt a) (A.radialAt b)
    (A.mem_boundaryVerts.mp ha) (A.mem_boundaryVerts.mp hb)

private def incidentGraph (f : A.Faces) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ G.edgeSet ∧ TraceIncident (A.drawing.openEdgeTrace e) f}

omit [Fintype V] in
private theorem incidentGraph_adj {f : A.Faces} {v w : V} :
    (A.incidentGraph f).Adj v w ↔ G.Adj v w ∧ TraceIncident (A.drawing.openEdgeTrace s(v,w)) f := by
  rw [incidentGraph, fromEdgeSet_adj]
  exact ⟨And.left, fun h => ⟨h, h.1.ne⟩⟩

omit [Fintype V] in
private theorem mem_incidentGraph_edges {f : A.Faces} {e : Sym2 V} :
    e ∈ (A.incidentGraph f).edgeSet ↔ e ∈ G.edgeSet ∧ TraceIncident (A.drawing.openEdgeTrace e) f := by
  obtain ⟨a,b⟩ := e
  exact A.incidentGraph_adj

private def incidentGraphEquiv (f : A.Faces) :
    (A.incidentGraph f).edgeSet ≃ {e : G.edgeSet // TraceIncident (A.drawing.openEdgeTrace e.val) f} where
  toFun e := ⟨⟨e.val, (A.mem_incidentGraph_edges.mp e.property).1⟩,
    (A.mem_incidentGraph_edges.mp e.property).2⟩
  invFun e := ⟨e.val.val, A.mem_incidentGraph_edges.mpr ⟨e.val.property,e.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem incidentGraph_card (f : A.Faces) :
    (A.incidentGraph f).edgeFinset.card = {e : G.edgeSet | TraceIncident (A.drawing.openEdgeTrace e.val) f}.ncard := by
  rw [(A.incidentGraph f).edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (A.incidentGraphEquiv f)

private theorem degree_incidentGraph_ge_two {f : A.Faces} {v : V} (hv : v ∈ A.boundaryVerts f)
    (degree : 2 ≤ G.degree v) : 2 ≤ (A.incidentGraph f).degree v := by
  have hd : 2 ≤ Fintype.card (Outgoing G v) := (card_outgoing (G := G) v).symm ▸ degree
  have pos : 0 < Fintype.card (Outgoing G v) := by omega
  obtain ⟨ref⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨a,b,hab,hₐ,hᵦ⟩ := (A.portOrder ref).two_incident_edges hd (A.mem_boundaryVerts.mp hv)
  rw [← (A.incidentGraph f).card_neighborFinset_eq_degree]
  apply Finset.one_lt_card_iff.mpr
  refine ⟨a.val.snd, b.val.snd, ?_, ?_, fun he => hab (Dart.ext _ _ (Prod.ext (a.property.trans b.property.symm) he))⟩
  · refine ((A.incidentGraph f).mem_neighborFinset v _).mpr (A.incidentGraph_adj.mpr ?_)
    have hadj := a.val.adj
    change G.Adj a.val.fst a.val.snd at hadj
    rw [a.property] at hadj
    have hi : s(v,a.val.snd) = a.val.edge :=
      (congrArg (fun u => s(u,a.val.snd)) a.property).symm.trans a.val.sym2Mk_fst_snd
    exact ⟨hadj, by rw [hi]; exact hₐ⟩
  · refine ((A.incidentGraph f).mem_neighborFinset v _).mpr (A.incidentGraph_adj.mpr ?_)
    have hadj := b.val.adj
    change G.Adj b.val.fst b.val.snd at hadj
    rw [b.property] at hadj
    have hi : s(v,b.val.snd) = b.val.edge :=
      (congrArg (fun u => s(u,b.val.snd)) b.property).symm.trans b.val.sym2Mk_fst_snd
    exact ⟨hadj, by rw [hi]; exact hᵦ⟩

private theorem no_four_vertex_face (complete : G = ⊤) (card : Fintype.card V = 4)
    (f : A.Faces) (all : ∀ v, v ∈ A.boundaryVerts f) : False := by
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have conn : G.Connected := by rw [complete]; exact connected_top
  have edges : G.edgeSet.ncard = 6 := by
    have h := congrArg (fun H : SimpleGraph V => Nat.card H.edgeSet) complete
    rw [← Nat.card_coe_set_eq, h, Nat.card_eq_fintype_card, ← (⊤ : SimpleGraph V).edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two, card]
    decide
  have euler := (A.drawing.euler_face_identity G le_rfl conn).2
  rw [Nat.card_eq_fintype_card, card, edges] at euler
  have nfaces : Nat.card A.Faces * 3 = G.edgeSet.ncard * 2 := by
    change Nat.card (TraceFace (A.drawing.trace G.edgeSet)) * 3 = G.edgeSet.ncard * 2
    rw [edges]
    omega
  have three := (A.drawing.face_edge_card_of_saturation (by omega) nfaces).1 f
  have Hedges := (A.incidentGraph_card f).trans three
  have degree (v : V) : 2 ≤ (A.incidentGraph f).degree v := by
    apply A.degree_incidentGraph_ge_two (all v)
    have h := congrArg (fun H : SimpleGraph V => Nat.card (H.neighborSet v)) complete
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      G.card_neighborSet_eq_degree, (⊤ : SimpleGraph V).card_neighborSet_eq_degree] at h
    rw [h, ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr (fun _ h => h), card]
    decide
  have sum : ∑ _ : V, 2 ≤ ∑ v : V, (A.incidentGraph f).degree v :=
    Finset.sum_le_sum fun v _ => degree v
  rw [(A.incidentGraph f).sum_degrees_eq_twice_card_edges, Hedges,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card] at sum
  omega

theorem boundaryVerts_card_le_three (hm : Maximal IsPlanar G) (g : A.Faces) :
    (A.boundaryVerts g).card ≤ 3 := by
  by_contra! h
  obtain ⟨s, hs, card⟩ := Finset.exists_subset_card_eq (show 4 ≤ (A.boundaryVerts g).card by omega)
  let W := {v : V // v ∈ s}
  let e : W ↪ V := Function.Embedding.subtype _
  let C := A.comap e
  have complete : G.comap e = ⊤ := by
    apply le_antisymm le_top
    intro a b hab
    have hne : e a ≠ e b := fun h => hab (e.injective h)
    exact A.boundaryVerts_clique hm (hs a.property) (hs b.property) hne
  have cardW : Fintype.card W = 4 := (Fintype.card_coe s).trans card
  let f := traceFaceMap (A.comap_trace_subset e) g
  have hsub := closure_mono (A.face_carrierIn_subset_comap e g)
  exact C.no_four_vertex_face complete cardW f (fun w => C.mem_boundaryVerts.mpr
    (hsub (A.mem_boundaryVerts.mp (hs w.property))))

end Finite

end FiveMinus.PlaneMap.RadialDrawing

namespace FiveMinus.PlaneMap.RadialDrawing

open Set SimpleGraph
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} (A : RadialDrawing G)

private theorem endpoints_of_incident {f : A.Faces} (a : G.Dart)
    (h : TraceIncident (A.drawing.openEdgeTrace a.edge) f) :
    a.fst ∈ A.boundaryVerts f ∧ a.snd ∈ A.boundaryVerts f := by
  have h := A.drawing.edgeTrace_subset_frontier_of_incident a.adj h
  rw [A.drawing.edgeTrace_mk a.adj] at h
  exact ⟨A.mem_boundaryVerts.mpr (h ⟨0,(A.drawing.complexArc a.adj).source⟩).1,
    A.mem_boundaryVerts.mpr (h ⟨1,(A.drawing.complexArc a.adj).target⟩).1⟩

private theorem distinct_sectors (P : ∀ v, PortOrder A v) {a : G.Dart}
    (nonbridge : ¬ G.IsBridge a.edge) :
    PortOrders.sector P ((PortOrders.rotation P).rot.symm a) ≠ PortOrders.sector P a := by
  obtain ⟨f,g,hfg,hf,hg⟩ := A.drawing.exists_distinct_incident_faces_of_not_isBridge a.adj nonbridge
  intro h
  have only (q : A.Faces) (hq : TraceIncident (A.drawing.openEdgeTrace a.edge) q) :
      q = PortOrders.sector P a := by
    exact ((PortOrders.incident_iff_sectors P a q).mp hq).elim id (·.trans h)
  exact hfg ((only f hf).trans (only g hg).symm)

private def triangularSectors (P : ∀ v, PortOrder A v)
    (bounds : ∀ f : A.Faces, (A.boundaryVerts f).card ≤ 3) (nonbridge : ∀ a : G.Dart, ¬ G.IsBridge a.edge) :
    TriangularSectors (PortOrders.rotation P) A.Faces where
  sector := PortOrders.sector P
  distinct a := A.distinct_sectors P (nonbridge a)
  sides a := by
    have first := (PortOrders.incident_iff_sectors P a.symm (PortOrders.sector P a)).mp
      (by simpa only [Dart.edge_symm] using PortOrders.sector_incident P a)
    have second := (PortOrders.incident_iff_sectors P a.symm
      (PortOrders.sector P ((PortOrders.rotation P).rot.symm a))).mp
      (by simpa only [Dart.edge_symm] using PortOrders.predecessor_incident P a)
    rcases first with first | first <;> rcases second with second | second
    · exact (A.distinct_sectors P (nonbridge a) (second.trans first.symm)).elim
    · exact Or.inl ⟨first,second⟩
    · exact Or.inr ⟨first,second⟩
    · exact (A.distinct_sectors P (nonbridge a) (second.trans first.symm)).elim
  boundary := A.boundaryVerts
  boundary_card := bounds
  tail_mem a := ⟨(A.endpoints_of_incident a (PortOrders.sector_incident P a)).1,
    (A.endpoints_of_incident a (PortOrders.predecessor_incident P a)).1⟩
  head_mem a := ⟨(A.endpoints_of_incident a (PortOrders.sector_incident P a)).2,
    (A.endpoints_of_incident a (PortOrders.predecessor_incident P a)).2⟩

theorem spherical_of_face_bounds (connected : G.Connected) (nonisolated : ∀ a, ∃ b, G.Adj a b)
    (bounds : ∀ f : A.Faces, (A.boundaryVerts f).card ≤ 3) (nonbridge : ∀ a : G.Dart, ¬ G.IsBridge a.edge)
    (edges : G.edgeFinset.card + 6 = 3 * Fintype.card V) : Nonempty (SphericalTriangulation G) :=
  (A.triangularSectors (A.allPortOrders nonisolated) bounds nonbridge).spherical connected nonisolated edges

include A in
theorem spherical_of_maximal (hm : Maximal IsPlanar G) (large : 4 ≤ Fintype.card V) :
    Nonempty (SphericalTriangulation G) := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have connected := A.drawing.connected_of_maximal_radial hm A.radius A.port A.radialAt
  have nonisolated := connected.preconnected.exists_adj_of_nontrivial
  have bound := A.boundaryVerts_card_le_three hm
  have faceBound (f : A.Faces) : (A.drawing.boundaryVertices f).ncard ≤ 3 := by
    have eq : A.drawing.boundaryVertices f = (A.boundaryVerts f : Set V) := by
      ext v
      exact (A.mem_boundaryVerts (f := f) (v := v)).symm
    rw [eq, Set.ncard_coe_finset]
    exact bound f
  have many : 3 ≤ G.edgeSet.ncard := by
    have h := connected.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    omega
  have nonbridge (a : G.Dart) : ¬ G.IsBridge a.edge :=
    A.drawing.not_isBridge_of_face_bound many faceBound a.adj
  have sat := A.drawing.face_edge_saturation_of_face_bound many faceBound
  have edgeCount : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card.trans G.edgeFinset_card.symm
  have exactEuler := (A.drawing.euler_face_identity G le_rfl connected).2
  rw [(Nat.card_eq_fintype_card : Nat.card V = Fintype.card V), edgeCount] at exactEuler
  rw [edgeCount] at sat
  exact A.spherical_of_face_bounds connected nonisolated bound nonbridge (by omega)

end FiveMinus.PlaneMap.RadialDrawing

namespace FiveMinus.PlaneMap

universe u

/-- A maximal planar graph on at least four vertices has a triangulated
sphere rotation system on its own darts. -/
theorem sphericalTriangulation_of_maximal {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hm : Maximal SimpleGraph.IsPlanar G) (large : 4 ≤ Fintype.card V) :
    Nonempty (SphericalTriangulation G) := by
  obtain ⟨d⟩ := hm.1
  obtain ⟨A⟩ := exists_radialDrawing d
  exact A.spherical_of_maximal hm large

end FiveMinus.PlaneMap
