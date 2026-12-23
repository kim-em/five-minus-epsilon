module

public import FiveMinus.MillerCotree

@[expose] public section

/-! Fundamental cycles and face partitions of sphere rotation systems. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap
open scoped BigOperators Classical

noncomputable section

variable {D : Type*} [Fintype D] (M : RotationSystem D)

private theorem cotree_degree_le_perimeter (T : SimpleGraph M.Vertex) (f : M.Face) :
    (cotree M T).degree f ≤ M.perimeter f := by
  rw [← card_neighborSet_eq_degree]
  let A := (cotree M T).neighborSet f
  have h (g : A) : ∃ d, M.face d = f ∧ M.face (M.rev d) = g.val := by
    obtain ⟨_, d, hd, hg, _⟩ := show (cotree M T).Adj f g.val from g.property
    exact ⟨d, hd, hg⟩
  choose d hd hd' using h
  let k (g : A) : {a // M.face a = f} := ⟨d g, hd g⟩
  exact Fintype.card_le_of_injective k (fun a b hab => Subtype.ext ((hd' a).symm.trans
    ((congrArg (fun z : {a // M.face a = f} => M.face (M.rev z.val)) hab).trans (hd' b))))

private theorem acyclic_even_eq_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hacyclic : G.IsAcyclic) (heven : ∀ v, Even (G.degree v)) : G = ⊥ := by
  by_contra h
  obtain ⟨v, p, hp⟩ := exists_isCycle_of_forall_degree_ne_one
    (fun v hv => Nat.not_even_one (hv ▸ heven v)) h
  exact hacyclic p hp

private theorem mapLe_twice {V : Type*} {G H J : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : G ≤ H) (k : H ≤ J) :
    (p.mapLe h).mapLe k = p.mapLe (h.trans k) := by
  induction p <;> simp [*]

set_option maxHeartbeats 500000 in
/-- A dual tree edge divides the faces according to the two sides of the
fundamental cycle of the corresponding primal edge. -/
theorem fundamental_boundary {T : SimpleGraph M.Vertex} (hm : SimplePrimal M) (hs : M.Sphere)
    (hle : T ≤ primal M) (ht : T.IsTree) (d : D) (hn : ¬ T.Adj (M.tail d) (M.head d)) :
    let S : Finset M.Face := (cotree M T).edgeSide (M.face d) (M.face (M.rev d))
    ∃ c : (primal M).Walk (M.head d) (M.head d), c.IsCycle ∧
      c.edgeSet = (boundary M S).edgeSet ∧ c.length = T.dist (M.tail d) (M.head d) + 1 ∧
      ∃ q : T.Path (M.tail d) (M.head d),
        c = .cons (show (primal M).Adj (M.tail d) (M.head d) from ⟨hm.no_loop d, d, rfl, rfl⟩).symm
          (q.val.mapLe hle) := by
  let S : Finset M.Face := (cotree M T).edgeSide (M.face d) (M.face (M.rev d))
  let B := boundary M (S : Set M.Face)
  let e := s(M.tail d, M.head d)
  have hcotree := cotree_isTree M hm hs hle ht
  have hdAdj : (cotree M T).Adj (M.face d) (M.face (M.rev d)) :=
    (hcotree.2 (M.edge d) hn).1
  have hbridge := (isAcyclic_iff_forall_adj_isBridge.mp hcotree.1.isAcyclic) hdAdj
  have hdSides : (M.face d ∈ S) ≠ (M.face (M.rev d) ∈ S) :=
    fun he => hbridge.notMem_edgeSide (he ▸ self_mem_edgeSide _ _ _)
  have hbAdj : B.Adj (M.tail d) (M.head d) := ⟨hm.no_loop d, d, rfl, rfl, hdSides⟩
  have hrest : B.deleteEdges {e} ≤ T := by
    intro u v huv
    obtain ⟨hB, hne⟩ := deleteEdges_adj.mp huv
    obtain ⟨_, a, rfl, rfl, ha⟩ := show B.Adj u v from hB
    by_contra haT
    have haAdj : (cotree M T).Adj (M.face a) (M.face (M.rev a)) :=
      (hcotree.2 (M.edge a) haT).1
    have hdu : dualEdge M (M.edge d) = dualEdge M (M.edge a) := by
      by_contra hne
      exact ha (propext (haAdj.mem_edgeSide_iff (Ne.symm hne)))
    have he := (hcotree.2 (M.edge d) hn).2 (M.edge a) haT hdu
    exact hne (Set.mem_singleton_iff.mpr (congrArg (primalEdge M) he).symm)
  obtain ⟨Cs, hCs, _, hcover⟩ := (forall_even_degree_iff_exists_cycle_partition B).mp
    (boundary_even M hm S)
  obtain ⟨C, hC, heC⟩ := Set.mem_sUnion.mp (show e ∈ ⋃₀ Cs from hcover.symm ▸ hbAdj)
  obtain ⟨v, p, hp, rfl⟩ := hCs C hC
  have hpath := (adj_and_reachable_delete_edges_iff_exists_cycle (G := B)).mpr ⟨v, p, hp, heC⟩ |>.2
  let q := hpath.some.toPath
  let qB := q.val.mapLe (B.deleteEdges_le {e})
  let qT := q.val.mapLe hrest
  have hq : s(M.head d, M.tail d) ∉ qB.edges := by
    rw [Walk.edges_mapLe_eq_edges]
    intro he
    have hqEdge := q.val.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at hqEdge
    exact hqEdge.2 (Set.mem_singleton_iff.mpr Sym2.eq_swap)
  let c : B.Walk (M.head d) (M.head d) := .cons hbAdj.symm qB
  have hc : c.IsCycle := Path.cons_isCycle (⟨qB, q.property.mapLe _⟩ : B.Path _ _) hbAdj.symm hq
  have hlen : c.length = T.dist (M.tail d) (M.head d) + 1 := by
    obtain ⟨r, hr, hdist⟩ := (ht.connected (M.tail d) (M.head d)).exists_path_of_dist
    have heq := (ht.isAcyclic.subsingleton_path (M.tail d) (M.head d)).elim
      ⟨qT, q.property.mapLe hrest⟩ ⟨r, hr⟩
    change qB.length + 1 = _
    rw [Walk.length_mapLe, ← Walk.length_mapLe hrest q.val]
    exact congrArg (· + 1) ((congrArg (fun p : T.Path _ _ => p.val.length) heq).trans hdist)
  have he : e ∈ c.edgeSet := by simp [e, c, Sym2.eq_swap]
  have hb : B.deleteEdges c.edgeSet ≤ T := by
    refine le_trans ?_ hrest
    intro u v huv
    have h := deleteEdges_adj.mp huv
    exact deleteEdges_adj.mpr ⟨h.1, fun h' => h.2 (by simpa only [Set.mem_singleton_iff.mp h'] using he)⟩
  have hcovers : c.edgeSet = B.edgeSet := by
    have hev (v : M.Vertex) : Even ((B.deleteEdges c.edgeSet).degree v) :=
      (hc.isTrail.even_degree_deleteEdges_iff v).mpr
        (iff_of_true (boundary_even M hm S v) (fun h => (h rfl).elim))
    have ha : (B.deleteEdges c.edgeSet).IsAcyclic := ht.isAcyclic.anti hb
    have hbot := acyclic_even_eq_bot ha hev
    have hsub : B.edgeSet ⊆ c.edgeSet := by
      rwa [← edgeSet_eq_empty, edgeSet_deleteEdges, Set.sdiff_eq_empty] at hbot
    exact Set.Subset.antisymm c.edgeSet_subset_edgeSet hsub
  refine ⟨c.mapLe (boundary_le_primal M S), hc.mapLe _, ?_, ?_, ⟨qT, q.property.mapLe hrest⟩, ?_⟩
  · rwa [Walk.edgeSet_mapLe_eq_edgeSet]
  · rwa [Walk.length_mapLe]
  · simp only [c, qB, qT, Walk.map_cons, mapLe_twice]

/-- A triangulated sphere has a fundamental cycle with both face weights at
most two thirds of the total, up to the rounding of one third of a unit. -/
theorem exists_fundamental_separator {T : SimpleGraph M.Vertex} (hm : SimplePrimal M) (hs : M.Sphere)
    (hle : T ≤ primal M) (ht : T.IsTree) (htri : ∀ f, M.perimeter f ≤ 3)
    (w : M.Face → ℕ) (hw : ∀ f, w f ≤ 1) (hpos : 1 < ∑ f, w f) :
    ∃ (d : D) (S : Finset M.Face) (c : (primal M).Walk (M.head d) (M.head d)),
      c.IsCycle ∧ c.edgeSet = (boundary M S).edgeSet ∧
      c.length = T.dist (M.tail d) (M.head d) + 1 ∧
      3 * (∑ f ∈ S, w f) ≤ 2 * (∑ f, w f) + 1 ∧
      3 * (∑ f ∈ Sᶜ, w f) ≤ 2 * (∑ f, w f) + 1 ∧
      ∃ q : T.Path (M.tail d) (M.head d),
        c = .cons (show (primal M).Adj (M.tail d) (M.head d) from ⟨hm.no_loop d, d, rfl, rfl⟩).symm
          (q.val.mapLe hle) := by
  have hdual := (cotree_isTree M hm hs hle ht).1
  obtain ⟨u, v, ha, hu, hv⟩ := exists_balanced_edge hdual w hw
    (fun f => (cotree_degree_le_perimeter M T f).trans (htri f)) hpos
  obtain ⟨huv, d, rfl, rfl, hn⟩ := show (cotree M T).Adj u v from ha
  let S := (cotree M T).edgeSide (M.face d) (M.face (M.rev d))
  obtain ⟨c, hc, he, hl, hq⟩ := fundamental_boundary M hm hs hle ht d hn
  refine ⟨d, S, c, hc, he, hl, hv, ?_, hq⟩
  have hb := (isAcyclic_iff_forall_adj_isBridge.mp hdual.isAcyclic) ha
  rw [hb.compl_edgeSide hdual.connected.preconnected]
  exact hu.trans (Nat.le_add_right _ _)

end

end FiveMinus.Miller
