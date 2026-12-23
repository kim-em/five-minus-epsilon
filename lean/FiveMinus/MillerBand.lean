module

public import FiveMinus.MillerLayers
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-! The degree and connectivity tests needed for a shortcut in a band of levels. -/

namespace FiveMinus.Miller
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem cycle_through_edge (h : ∀ v, Even (G.degree v)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ e ∈ p.edges := by
  obtain ⟨C, hC, _, hcover⟩ := (forall_even_degree_iff_exists_cycle_partition G).mp h
  obtain ⟨P, hP, heP⟩ := Set.mem_sUnion.mp (hcover.symm ▸ he)
  obtain ⟨v, p, hp, rfl⟩ := hC P hP
  exact ⟨v, p, hp, heP⟩

/-- If just two edges leave a vertex set of an even graph, both belong to one
connected component. Indeed a cycle cannot leave that vertex set only once. -/
theorem two_crossing_edges_reachable (heven : ∀ v, Even (G.degree v)) (S : Set V)
    {a b c d : V} (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∉ S) (hd : d ∉ S)
    (hcross : ∀ u v, G.Adj u v → u ∈ S → v ∉ S → s(u, v) = s(a, b) ∨ s(u, v) = s(c, d)) :
    G.Reachable a c := by
  have h := (adj_and_reachable_delete_edges_iff_exists_cycle (G := G)).mpr
    (cycle_through_edge heven (show s(a, b) ∈ G.edgeSet from hab))
  obtain ⟨p⟩ := h.2
  obtain ⟨⟨⟨u, v⟩, huv⟩, hmem, hu, hv⟩ := p.exists_boundary_dart S ha hb
  have hh := deleteEdges_adj.mp huv
  rcases hcross u v hh.1 hu hv with he | he
  · exact (hh.2 (Set.mem_singleton_iff.mpr he)).elim
  · have huc : u = c := (Sym2.eq_iff.mp he).elim And.left (fun h => (hd (h.1 ▸ hu)).elim)
    subst u
    have hmem : c ∈ p.support := p.dart_fst_mem_support_of_mem_darts hmem
    exact (p.takeUntil c hmem).reachable.mono (G.deleteEdges_le _)

/-- A nonempty even graph of maximum degree three with one component of
nonisolated vertices is a simple cycle. -/
theorem cycle_of_connected_even_graph (heven : ∀ v, Even (G.degree v))
    (hdegree : ∀ v, G.degree v ≤ 3) {a b : V} (hab : G.Adj a b)
    (hconn : ∀ v, (G.neighborSet v).Nonempty → G.Reachable a v) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.edgeSet = G.edgeSet := by
  have hcyc : G.IsCycles := by
    intro v hv
    have hpos := (G.degree_pos_iff_mem_support (v := v)).mpr hv
    have hle := hdegree v
    obtain ⟨k, hk⟩ := heven v
    rw [ncard_neighborSet]
    omega
  let C := G.connectedComponentMk a
  obtain ⟨p, hp, hpVerts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := C) ConnectedComponent.connectedComponentMk_mem ⟨b, hab⟩
  refine ⟨p, hp, Set.Subset.antisymm p.edgeSet_subset_edgeSet ?_⟩
  intro e
  refine e.inductionOn fun u v huv => ?_
  have hadj : G.Adj u v := huv
  have hu : u ∈ p.toSubgraph.verts := by
    rw [hpVerts]
    exact (ConnectedComponent.mem_supp_iff C u).mpr
      (ConnectedComponent.sound (hconn u ⟨v, hadj⟩).symm)
  rw [← Walk.edgeSet_toSubgraph]
  exact (hp.adj_toSubgraph_iff_of_isCycles hcyc hu v).mpr hadj

/-- A cycle using only edges of a second simple cycle uses all its edges. -/
theorem cycle_edges_eq_of_subset {a b : V} {p : G.Walk a a} {q : G.Walk b b}
    (hp : p.IsCycle) (hq : q.IsCycle) (hle : p.edgeSet ⊆ q.edgeSet) :
    p.edgeSet = q.edgeSet := by
  let H := q.toSubgraph.spanningCoe
  have hH : H.IsCycles := hq.isCycles_spanningCoe_toSubgraph
  have hs : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
    exact hle he
  let p' := p.transfer H hs
  have hp' : p'.IsCycle := hp.transfer hs
  have hp₀ : a ∈ p'.toSubgraph.verts := p'.mem_verts_toSubgraph.mpr p'.start_mem_support
  have hclosure {x y : V} (hx : x ∈ p'.toSubgraph.verts) (he : H.Adj x y) :
      y ∈ p'.toSubgraph.verts :=
    p'.toSubgraph.edge_vert ((hp'.adj_toSubgraph_iff_of_isCycles hH hx y).mpr he).symm
  have hreach {x : V} (h : H.Reachable a x) : x ∈ p'.toSubgraph.verts := by
    have ht := (reachable_iff_reflTransGen _ _).mp h
    clear h
    induction ht with
    | refl => exact hp₀
    | tail _ hadj ih => exact hclosure ih hadj
  have ha : a ∈ q.toSubgraph.verts := q.toSubgraph.edge_vert (p'.adj_snd hp'.not_nil)
  refine Set.Subset.antisymm hle ?_
  intro e
  refine e.inductionOn fun x y hxy => ?_
  have he : q.toSubgraph.Adj x y := by rwa [← Walk.edgeSet_toSubgraph] at hxy
  have hx : x ∈ q.toSubgraph.verts := q.toSubgraph.edge_vert he
  have hr : H.Reachable a x := by
    exact (q.toSubgraph_connected.coe ⟨a, ha⟩ ⟨x, hx⟩).map q.toSubgraph.coeEmbeddingSpanningCoe.toHom
  have h' := (hp'.adj_toSubgraph_iff_of_isCycles hH (hreach hr) y).mpr he
  have hmem : s(x, y) ∈ p'.toSubgraph.edgeSet := h'
  rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_transfer] at hmem
  exact hmem

/-- Once the pieces crossing a band are connected within its even boundary,
no separate boundary cycle can be left on either level. -/
theorem band_boundary_is_cycle {P I O : SimpleGraph V} (hp : P ≤ G)
    (hG : G ≤ P ⊔ (I ⊔ O)) (hdisjoint : Disjoint I.support O.support)
    (heven : ∀ v, Even (G.degree v)) (hdegree : ∀ v, G.degree v ≤ 3)
    {a b : V} (hab : P.Adj a b) (hreach : ∀ v ∈ P.support, G.Reachable a v)
    (hI : I = ⊥ ∨ ∃ (u : V) (q : I.Walk u u), q.IsCycle ∧ q.edgeSet = I.edgeSet ∧
      ∃ z, z ∈ P.support ∧ z ∈ I.support)
    (hO : O = ⊥ ∨ ∃ (u : V) (q : O.Walk u u), q.IsCycle ∧ q.edgeSet = O.edgeSet ∧
      ∃ z, z ∈ P.support ∧ z ∈ O.support) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.edgeSet = G.edgeSet := by
  apply cycle_of_connected_even_graph heven hdegree (hp hab)
  intro v hv
  by_contra hnv
  obtain ⟨w, hw⟩ := hv
  obtain ⟨z, p, hpath, hed⟩ := cycle_through_edge heven (show s(v, w) ∈ G.edgeSet from hw)
  have hvp := p.fst_mem_support_of_mem_edges hed
  have hno (x : V) (hx : x ∈ p.support) : x ∉ P.support := fun h =>
    hnv ((hreach x h).trans (p.reachable_of_mem_support hx hvp))
  have hsub : ∀ e ∈ p.edges, e ∈ (I ⊔ O).edgeSet := by
    intro e
    refine e.inductionOn fun x y hxy => ?_
    have he : (P ⊔ (I ⊔ O)).Adj x y := hG (p.adj_of_mem_edges hxy)
    rcases (sup_adj _ _ _ _).mp he with h | h
    · exact (hno x (p.fst_mem_support_of_mem_edges hxy) ⟨y, h⟩).elim
    · exact h
  let p' := p.transfer (I ⊔ O) hsub
  have hp' := hpath.transfer hsub
  have hfirst := p'.adj_snd hp'.not_nil
  have hin (A B : SimpleGraph V) (hd : Disjoint A.support B.support)
      (hcover : ∀ e ∈ p.edges, e ∈ (A ⊔ B).edgeSet) (hz : z ∈ A.support)
      (hA : A = ⊥ ∨ ∃ (u : V) (q : A.Walk u u), q.IsCycle ∧ q.edgeSet = A.edgeSet ∧
        ∃ x, x ∈ P.support ∧ x ∈ A.support) : False := by
    have hwalk {x y : V} (q : G.Walk x y) (hx : x ∈ A.support)
        (hq : ∀ e ∈ q.edges, e ∈ (A ⊔ B).edgeSet) : ∀ e ∈ q.edges, e ∈ A.edgeSet := by
      induction q with
      | nil => simp
      | @cons x y z he q ih =>
        have hadj : (A ⊔ B).Adj x y := hq s(x, y) (by simp)
        have h : A.Adj x y := (sup_adj _ _ _ _).mp hadj |>.resolve_right
          (fun h => Set.disjoint_left.mp hd hx ⟨y, h⟩)
        intro e he'
        rcases List.mem_cons.mp he' with rfl | h'
        · exact h
        · exact ih ⟨x, h.symm⟩ (fun _ he => hq _ (by simp [he])) _ h'
    have hpa := hwalk p hz hcover
    rcases hA with rfl | ⟨u, q, hq, hqSet, x, hxP, hxA⟩
    · simp at hz
    let pA := p.transfer A hpa
    have hpA := hpath.transfer hpa
    have hq' : pA.edgeSet ⊆ q.edgeSet := hqSet.symm ▸ pA.edgeSet_subset_edgeSet
    have heq := cycle_edges_eq_of_subset hpA hq hq'
    have heq' : p.edgeSet = A.edgeSet := by simpa [pA, hqSet] using heq
    obtain ⟨y, hy⟩ := hxA
    have hxy : s(x, y) ∈ p.edgeSet := heq'.symm ▸ (show s(x, y) ∈ A.edgeSet from hy)
    exact hno x (p.fst_mem_support_of_mem_edges hxy) hxP
  rcases (sup_adj _ _ _ _).mp hfirst with hfirst | hfirst
  · exact hin I O hdisjoint hsub ⟨p'.snd, hfirst⟩ hI
  · exact hin O I hdisjoint.symm (by simpa only [sup_comm] using hsub) ⟨p'.snd, hfirst⟩ hO

end FiveMinus.Miller
