module

public import FiveMinus.PlaneMapSubdiscBound

@[expose] public section

/-! The two retained skeletons used to exclude chords and isolated interior vertices. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Disc

open SimpleGraph Finset
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

theorem mem_rim_iff_boundary {v : M.Vertex} :
    v ∈ P.rim ↔ ∃ i, P.boundaryVertex i = v := by
  constructor
  · intro hv
    obtain ⟨a, _, ha⟩ := mem_image.mp hv
    obtain ⟨i, he⟩ := P.dart_surj_boundary a.property
    exact ⟨i, (congrArg M.tail he).trans ha⟩
  · rintro ⟨i, rfl⟩
    exact P.boundary_mem i

/-- The host graph restricted to the selected vertices, with the same ambient vertex names. -/
def retainedVertexGraph (F : Finset M.Vertex) : SimpleGraph M.Vertex :=
  (M.underlyingGraph.induce (F : Set M.Vertex)).spanningCoe

omit [Fintype D] in
private theorem retainedVertexGraph_le (F : Finset M.Vertex) :
    retainedVertexGraph F ≤ M.underlyingGraph :=
  M.underlyingGraph.spanningCoe_induce_le _

omit [Fintype D] in
private theorem retainedVertexGraph_adj {F : Finset M.Vertex} {a b : M.Vertex} :
    (retainedVertexGraph F).Adj a b ↔ a ∈ F ∧ b ∈ F ∧ M.underlyingGraph.Adj a b := by
  constructor
  · rintro ⟨_, x, y, h, rfl, rfl⟩
    exact ⟨x.2, y.2, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨h.ne, ⟨a, ha⟩, ⟨b, hb⟩, h, rfl, rfl⟩

variable {F : Finset M.Vertex} (sub : P.rim ⊆ F)

include sub in
private theorem retained_rim_adj {i j : Fin P.rimLength} (h : (cycleGraph P.rimLength).Adj i j) :
    (retainedVertexGraph F).Adj (P.boundaryVertex i) (P.boundaryVertex j) :=
  retainedVertexGraph_adj.mpr ⟨sub (P.boundary_mem i), sub (P.boundary_mem j), P.rim_adj h⟩

include sub in
private theorem retained_keeps :
    ∀ a, M.face a = P.outside → a ∈ (Retained.ofGraph (retainedVertexGraph F)).darts := by
  intro a ha
  obtain ⟨i, rfl⟩ := P.dart_surj_boundary ha
  change (retainedVertexGraph F).Adj (M.tail (P.dart i)) (M.head (P.dart i))
  rw [← M.tail_facePerm, P.dart_finRotate]
  exact P.retained_rim_adj sub (P.cycle_adj_finRotate i)

include sub in
private theorem retained_support
    (attach : ∀ v ∈ F, v ∉ P.rim →
      ∃ i j : Fin P.rimLength, i ≠ j ∧
        M.underlyingGraph.Adj v (P.boundaryVertex i) ∧ M.underlyingGraph.Adj v (P.boundaryVertex j)) :
    (retainedVertexGraph F).support = (F : Set M.Vertex) := by
  ext v
  constructor
  · rintro ⟨u, h⟩
    exact (retainedVertexGraph_adj.mp h).1
  · intro hv
    by_cases hr : v ∈ P.rim
    · obtain ⟨i, rfl⟩ := P.mem_rim_iff_boundary.mp hr
      exact ⟨_, P.retained_rim_adj sub (P.cycle_adj_finRotate i)⟩
    · obtain ⟨i, _, _, hi, _⟩ := attach v hv hr
      exact ⟨_, retainedVertexGraph_adj.mpr ⟨hv, sub (P.boundary_mem i), hi⟩⟩

include sub in
/-- A selected rim graph is facial if every other selected vertex has two distinct rim neighbors. -/
theorem retainedVertices_facial (hs : M.SimpleEdges)
    (attach : ∀ v ∈ F, v ∉ P.rim →
      ∃ i j : Fin P.rimLength, i ≠ j ∧
        M.underlyingGraph.Adj v (P.boundaryVertex i) ∧ M.underlyingGraph.Adj v (P.boundaryVertex j)) :
    (Retained.ofGraph (retainedVertexGraph F)).Facial := by
  let K := retainedVertexGraph F
  let H := K.induce K.support
  have support := P.retained_support sub attach
  let b (i : Fin P.rimLength) : K.support :=
    ⟨P.boundaryVertex i, ⟨_, P.retained_rim_adj sub (P.cycle_adj_finRotate i)⟩⟩
  have b_inj : Function.Injective b := fun _ _ h => P.boundaryVertex.injective (congrArg Subtype.val h)
  have rim {i j} (h : (cycleGraph P.rimLength).Adj i j) : H.Adj (b i) (b j) :=
    P.retained_rim_adj sub h
  let rimHom : cycleGraph P.rimLength →g H := ⟨b, fun {_ _} => rim⟩
  have large : 3 ≤ Fintype.card K.support := P.length.trans (by
    have h := Fintype.card_le_of_injective b b_inj
    rwa [Fintype.card_fin] at h)
  have spoke (v : K.support) (outside : v.val ∉ P.rim) :
      ∃ i j : Fin P.rimLength, i ≠ j ∧ H.Adj v (b i) ∧ H.Adj v (b j) := by
    have hv : v.val ∈ F := (Set.ext_iff.mp support v.val).mp v.property
    obtain ⟨i, j, hij, hi, hj⟩ := attach v.val hv outside
    exact ⟨i, j, hij, retainedVertexGraph_adj.mpr ⟨hv, sub (P.boundary_mem i), hi⟩,
      retainedVertexGraph_adj.mpr ⟨hv, sub (P.boundary_mem j), hj⟩⟩
  apply Retained.facial_of_graph K (retainedVertexGraph_le F) P.sphere hs large
  · let i₀ : Fin P.rimLength := ⟨0, Nat.zero_lt_of_lt P.length⟩
    have reach (v : K.support) : H.Reachable v (b i₀) := by
      by_cases hv : v.val ∈ P.rim
      · obtain ⟨i, hi⟩ := P.mem_rim_iff_boundary.mp hv
        rw [← show b i = v from Subtype.ext hi]
        exact (preconnected_cycleGraph i i₀).map rimHom
      · obtain ⟨i, _, _, hi, _⟩ := spoke v hv
        exact hi.reachable.trans ((preconnected_cycleGraph i i₀).map rimHom)
    exact fun x y => (reach x).trans (reach y).symm
  · intro v
    obtain ⟨r, hr⟩ := FiveMinus.rim_reachable_after_delete P.length b_inj (fun {_ _} => rim) v
    have reach (x : {w : K.support // w ≠ v}) : (H.induce {w | w ≠ v}).Reachable r x := by
      by_cases hx : x.val.val ∈ P.rim
      · obtain ⟨i, hi⟩ := P.mem_rim_iff_boundary.mp hx
        have he : b i = x.val := Subtype.ext hi
        have hn : b i ≠ v := fun h => x.property (he.symm.trans h)
        exact (show (⟨b i, hn⟩ : {w : K.support // w ≠ v}) = x from Subtype.ext he) ▸ hr i hn
      · obtain ⟨i, j, hij, hi, hj⟩ := spoke x.val hx
        have step (t : Fin P.rimLength) (h : H.Adj x.val (b t)) (hn : b t ≠ v) :
            (H.induce {w | w ≠ v}).Reachable r x :=
          (hr t hn).trans (show (H.induce {w | w ≠ v}).Adj x ⟨b t, hn⟩ from h).reachable.symm
        by_cases hn : b i = v
        · exact step j hj (fun eq => hij (b_inj (hn.trans eq.symm)))
        · exact step i hi hn
    exact fun a b => (reach a).symm.trans (reach b)

private theorem retainedVertices_counts (hs : M.SimpleEdges)
    (attach : ∀ v ∈ F, v ∉ P.rim →
      ∃ i j : Fin P.rimLength, i ≠ j ∧
        M.underlyingGraph.Adj v (P.boundaryVertex i) ∧ M.underlyingGraph.Adj v (P.boundaryVertex j)) :
    let A := P.retainedVertices_facial sub hs attach
    let Q := A.skeletonDisc P (P.retained_keeps sub)
    Q.order + P.rimLength = F.card ∧
      (Retained.ofGraph (retainedVertexGraph F)).map.edgeCount = (retainedVertexGraph F).edgeFinset.card := by
  let T := Retained.ofGraph (retainedVertexGraph F)
  let Q := (P.retainedVertices_facial sub hs attach).skeletonDisc P (P.retained_keeps sub)
  let e := Retained.ofGraphIso (retainedVertexGraph F) (retainedVertexGraph_le F)
  constructor
  · have hsupport := P.retained_support sub attach
    let supportEquiv : (retainedVertexGraph F).support ≃ ↥F :=
      Equiv.subtypeEquivRight (fun v => Set.ext_iff.mp hsupport v)
    have hc : T.map.vertexCount = F.card := by
      rw [T.map.vertexCount_eq, ← Fintype.card_coe]
      exact Fintype.card_congr (e.toEquiv.trans supportEquiv)
    have h := Q.order_add_rimLength
    change Q.order + Q.rimLength = T.map.vertexCount at h
    have length : Q.rimLength = P.rimLength :=
      (P.retainedVertices_facial sub hs attach).outside_perimeter P _
    exact (congrArg (Q.order + ·) length).symm.trans (h.trans hc)
  · have hc := Fintype.card_congr (T.map.dartEquiv (T.simpleEdges hs))
    rw [T.map.card_darts, dart_card_eq_twice_card_edges, e.card_edgeFinset_eq,
      card_edgeFinset_induce_support] at hc
    change 2 * T.map.edgeCount = 2 * (retainedVertexGraph F).edgeFinset.card at hc
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc

private def rimGraph : SimpleGraph M.Vertex :=
  (cycleGraph P.rimLength).map P.boundaryVertex

private theorem rimGraph_count : (P.rimGraph).edgeFinset.card = P.rimLength := by
  unfold rimGraph
  convert (card_edgeFinset_map P.boundaryVertex (cycleGraph P.rimLength)).trans
    (FiveMinus.cycle_edges P.length) using 1
  congr!

include sub in
private theorem rimGraph_le : P.rimGraph ≤ retainedVertexGraph F := by
  rintro u v ⟨_, a, b, hab, rfl, rfl⟩
  exact P.retained_rim_adj sub hab

/-- The edge-induction hypothesis for the actual fillings of an induced skeleton. -/
def RetainedVerticesInduction (F : Finset M.Vertex) : Prop :=
  ∀ (A : (Retained.ofGraph (retainedVertexGraph F)).Facial)
    (keeps : ∀ a, M.face a = P.outside → a ∈ (Retained.ofGraph (retainedVertexGraph F)).darts),
    A.FillingInduction P keeps

/-- A rim chord gives the area bound from the smaller discs on its two sides. -/
theorem score_of_chord (hs : M.SimpleEdges) (hm : 2 ≤ P.order)
    {a b : Fin P.rimLength} (adj : M.underlyingGraph.Adj (P.boundaryVertex a) (P.boundaryVertex b))
    (chord : ¬ (cycleGraph P.rimLength).Adj a b)
    (ih : P.RetainedVerticesInduction P.rim) :
    283 / 100 + Area.rho * P.order ≤ P.score := by
  let F := P.rim
  have sub : P.rim ⊆ F := subset_rfl
  have attach : ∀ v ∈ F, v ∉ P.rim →
      ∃ i j : Fin P.rimLength, i ≠ j ∧
        M.underlyingGraph.Adj v (P.boundaryVertex i) ∧ M.underlyingGraph.Adj v (P.boundaryVertex j) :=
    fun v h hn => (hn h).elim
  let K := retainedVertexGraph F
  let S := Retained.ofGraph K
  let A := P.retainedVertices_facial sub hs attach
  let keeps := P.retained_keeps sub
  have counts := P.retainedVertices_counts sub hs attach
  have orderCount : (A.skeletonDisc P keeps).order + P.rimLength = P.rimLength := by
    exact counts.1.trans P.rim_card
  have hzero : (A.skeletonDisc P keeps).order = 0 := by omega
  have hz : P.rimLength < K.edgeFinset.card := by
    rw [← P.rimGraph_count]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨edgeFinset_mono (P.rimGraph_le sub), ?_⟩
    intro eq
    have hm : s(P.boundaryVertex a, P.boundaryVertex b) ∈ K.edgeFinset :=
      mem_edgeFinset.mpr (retainedVertexGraph_adj.mpr ⟨P.boundary_mem a, P.boundary_mem b, adj⟩)
    have hr : (P.rimGraph).Adj (P.boundaryVertex a) (P.boundaryVertex b) :=
      mem_edgeFinset.mp (eq.symm ▸ hm)
    exact chord ((SimpleGraph.Embedding.map P.boundaryVertex (cycleGraph P.rimLength)).map_adj_iff.mp hr)
  have hes : P.rimLength < S.map.edgeCount := counts.2.symm ▸ hz
  exact A.bound_of_chord_skeleton P keeps hm hzero hes (ih A keeps)

/-- An interior vertex whose neighbors all lie on the rim gives the area bound by
retaining the rim and its spokes and applying the induction hypothesis to the sectors. -/
theorem score_of_isolated_interior (hs : M.SimpleEdges) (hm : 2 ≤ P.order)
    {v : M.Vertex} (inside : v ∉ P.rim)
    (isolated : ∀ u, M.underlyingGraph.Adj v u → u ∈ P.rim)
    (degree : 5 ≤ M.underlyingGraph.degree v)
    (ih : P.RetainedVerticesInduction (insert v P.rim)) :
    283 / 100 + Area.rho * P.order ≤ P.score := by
  let F := insert v P.rim
  have sub : P.rim ⊆ F := subset_insert _ _
  have attach : ∀ x ∈ F, x ∉ P.rim →
      ∃ i j : Fin P.rimLength, i ≠ j ∧
        M.underlyingGraph.Adj x (P.boundaryVertex i) ∧ M.underlyingGraph.Adj x (P.boundaryVertex j) := by
    intro x hx hn
    have eq : x = v := (mem_insert.mp hx).resolve_right hn
    subst x
    have more : 1 < (M.underlyingGraph.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp more
    have ax : M.underlyingGraph.Adj v x := by simpa only [mem_neighborFinset] using hx
    have ay : M.underlyingGraph.Adj v y := by simpa only [mem_neighborFinset] using hy
    obtain ⟨i, hi⟩ := P.mem_rim_iff_boundary.mp (isolated x ax)
    obtain ⟨j, hj⟩ := P.mem_rim_iff_boundary.mp (isolated y ay)
    exact ⟨i, j, fun e => hne (hi.symm.trans ((congrArg P.boundaryVertex e).trans hj)),
      hi.symm ▸ ax, hj.symm ▸ ay⟩
  let K := retainedVertexGraph F
  let S := Retained.ofGraph K
  let A := P.retainedVertices_facial sub hs attach
  let keeps := P.retained_keeps sub
  have counts := P.retainedVertices_counts sub hs attach
  have orderCount : (A.skeletonDisc P keeps).order + P.rimLength = P.rimLength + 1 := by
    exact counts.1.trans (by simp [F, card_insert_of_notMem inside, P.rim_card])
  have hone : (A.skeletonDisc P keeps).order = 1 := by omega
  let spokes := (M.underlyingGraph.neighborFinset v).image (fun u => s(v, u))
  have spokeCount : spokes.card = M.underlyingGraph.degree v := by
    rw [← card_neighborFinset_eq_degree]
    apply card_image_of_injective
    intro x y eq
    rcases Sym2.eq_iff.mp eq with h | h
    · exact h.2
    · exact h.2.trans h.1
  have spokeSub : spokes ⊆ K.edgeFinset := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have adj : M.underlyingGraph.Adj v u := by simpa only [mem_neighborFinset] using hu
    exact mem_edgeFinset.mpr (retainedVertexGraph_adj.mpr
      ⟨mem_insert_self _ _, sub (isolated u adj), adj⟩)
  have disjoint : Disjoint (P.rimGraph).edgeFinset spokes := by
    apply Finset.disjoint_left.mpr
    intro x hr hsp
    obtain ⟨u, _, rfl⟩ := mem_image.mp hsp
    have h : P.rimGraph.Adj v u := mem_edgeFinset.mp hr
    obtain ⟨_, i, _, _, hi, _⟩ := h
    exact inside (hi ▸ P.boundary_mem i)
  have hsub : (P.rimGraph).edgeFinset ∪ spokes ⊆ K.edgeFinset :=
    union_subset (edgeFinset_mono (P.rimGraph_le sub)) spokeSub
  have hcount := card_le_card hsub
  rw [card_union_of_disjoint disjoint, P.rimGraph_count, spokeCount] at hcount
  have he : P.rimLength + 5 ≤ K.edgeFinset.card := by omega
  have hes : P.rimLength + 5 ≤ S.map.edgeCount := counts.2.symm ▸ he
  exact A.bound_of_spoke_skeleton P keeps hm hone hes (ih A keeps)

theorem adjacent_rim_vertices_of_small_score (hs : M.SimpleEdges) (hm : 2 ≤ P.order)
    (small : P.score < 283 / 100 + Area.rho * P.order)
    (ih : P.RetainedVerticesInduction P.rim) {a b : Fin P.rimLength}
    (adj : M.underlyingGraph.Adj (P.boundaryVertex a) (P.boundaryVertex b)) :
    (cycleGraph P.rimLength).Adj a b := by
  by_contra chord
  exact (not_le_of_gt small) (P.score_of_chord hs hm adj chord ih)

theorem interior_neighbor_of_small_score (hs : M.SimpleEdges) (hm : 2 ≤ P.order)
    (small : P.score < 283 / 100 + Area.rho * P.order)
    {v : M.Vertex} (inside : v ∉ P.rim) (degree : 5 ≤ M.underlyingGraph.degree v)
    (ih : P.RetainedVerticesInduction (insert v P.rim)) :
    ∃ u, u ∉ P.rim ∧ M.underlyingGraph.Adj v u := by
  by_contra h
  have rim (u : M.Vertex) (adj : M.underlyingGraph.Adj v u) : u ∈ P.rim := by
    by_contra hu
    exact h ⟨u, hu, adj⟩
  exact (not_le_of_gt small) (P.score_of_isolated_interior hs hm inside rim degree ih)

end FiveMinus.PlaneMap.RotationSystem.Disc
