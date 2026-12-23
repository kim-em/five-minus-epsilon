module

public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

@[expose] public section

/-! Weighted separators of the dual tree of a triangulation. -/

namespace FiveMinus.Miller
open Finset SimpleGraph
open scoped BigOperators Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The weight in the component of `v` after deleting `uv`. -/
noncomputable def sideWeight (G : SimpleGraph V) (w : V → ℕ) (u v : V) : ℕ :=
  ∑ x ∈ G.edgeSide v u, w x

private theorem dist_add_one_of_mem_side (ht : G.IsTree) {u v x : V} (h : G.Adj u v)
    (hx : x ∈ G.edgeSide v u) : G.dist x u = G.dist x v + 1 := by
  have hb := (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic) h.symm
  let p : G.Walk v x := (mem_edgeSide.mp hx).some.toPath.val.mapLe (G.deleteEdges_le {s(v, u)})
  have hp : p.IsPath := (mem_edgeSide.mp hx).some.toPath.property.mapLe _
  have hu : u ∉ p.support := by
    intro hu
    have hu' : u ∈ (mem_edgeSide.mp hx).some.toPath.val.support := by simpa [p] using hu
    exact hb.notMem_edgeSide (mem_edgeSide.mpr
      (((mem_edgeSide.mp hx).some.toPath.val.takeUntil u hu').reachable))
  have hdist {a : V} {q : G.Walk a x} (hq : q.IsPath) : G.dist a x = q.length := by
    obtain ⟨r, hr, hlen⟩ := (ht.connected a x).exists_path_of_dist
    exact hlen.symm.trans (congrArg (fun r : G.Path a x => r.val.length)
      ((ht.isAcyclic.subsingleton_path a x).elim ⟨r, hr⟩ ⟨q, hq⟩))
  rw [dist_comm (u := x) (v := u), dist_comm (u := x) (v := v),
    hdist (q := .cons h p) (hp.cons hu), hdist hp, Walk.length_cons]

private theorem mem_side_iff_dist_lt (ht : G.IsTree) {u v x : V} (h : G.Adj u v) :
    x ∈ G.edgeSide v u ↔ G.dist x v < G.dist x u := by
  constructor
  · intro hx
    rw [dist_add_one_of_mem_side ht h hx]
    omega
  · intro hx
    rcases (ht.connected v x).mem_edgeSide_or_mem_edgeSide (v := u) with h' | h'
    · exact h'
    · have := dist_add_one_of_mem_side ht h.symm h'
      omega

private theorem sum_sideWeight (ht : G.IsTree) (w : V → ℕ) (u : V) :
    (∑ v ∈ G.neighborFinset u, sideWeight G w u v) + w u = ∑ x, w x := by
  have hone (x : V) :
      (∑ v ∈ G.neighborFinset u, if x ∈ G.edgeSide v u then w x else 0) =
        if x = u then 0 else w x := by
    rw [← sum_filter]
    have hfilter : {v ∈ G.neighborFinset u | x ∈ G.edgeSide v u} =
        {v ∈ G.neighborFinset u | G.dist x v < G.dist x u} := by
      apply filter_congr
      intro v hv
      exact mem_side_iff_dist_lt ht ((mem_neighborFinset G u v).mp hv)
    rw [hfilter, sum_const, ht.card_filter_neighborFinset_dist_lt]
    by_cases hx : x = u
    · subst x; simp
    · simp [hx, Ne.symm hx]
  have heq : (∑ v ∈ G.neighborFinset u, sideWeight G w u v) = ∑ x ∈ univ.erase u, w x := by
    calc
      _ = ∑ v ∈ G.neighborFinset u, ∑ x, if x ∈ G.edgeSide v u then w x else 0 := by
        apply sum_congr rfl
        intro v _
        rw [sideWeight, ← sum_filter]
        congr 1
        ext x
        simp
      _ = ∑ x, ∑ v ∈ G.neighborFinset u, if x ∈ G.edgeSide v u then w x else 0 := sum_comm
      _ = _ := by
        rw [sum_congr rfl (fun x _ => hone x)]
        have hs (x : V) : (if x = u then 0 else w x) = (if x ≠ u then w x else 0) := by
          by_cases h : x = u <;> simp [h]
        simp only [hs]
        rw [← sum_filter]
        congr 1
        ext x
        simp
  rw [heq, sum_erase_add _ _ (mem_univ u)]

private theorem cost_comparison (ht : G.IsTree) (w : V → ℕ) {u v : V} (h : G.Adj u v) :
    (∑ x, w x * G.dist x u) + sideWeight G w v u =
      (∑ x, w x * G.dist x v) + sideWeight G w u v := by
  have hb := (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic) h.symm
  have hreindex (a b : V) : sideWeight G w a b = ∑ x, if x ∈ G.edgeSide b a then w x else 0 := by
    rw [sideWeight, ← sum_filter]
    congr 1
    ext x
    simp
  rw [hreindex, hreindex, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hc := hb.compl_edgeSide ht.connected.preconnected
  by_cases hx : x ∈ G.edgeSide v u
  · have hu : x ∉ G.edgeSide u v := Finset.disjoint_left.mp hb.disjoint_edgeSide hx
    simp [hx, hu, dist_add_one_of_mem_side ht h hx, Nat.mul_succ]
  · have hu : x ∈ G.edgeSide u v := by rwa [← hc, mem_compl]
    simp [hx, hu, dist_add_one_of_mem_side ht h.symm hu, Nat.mul_succ]

/-- A finite weighted tree has a vertex with at most half the weight in every branch. -/
theorem exists_centroid (ht : G.IsTree) (w : V → ℕ) :
    ∃ u, ∀ v, G.Adj u v → 2 * sideWeight G w u v ≤ ∑ x, w x := by
  have : Nonempty V := ht.connected.nonempty
  obtain ⟨u, _, hu⟩ := exists_min_image (univ : Finset V) (fun u => ∑ x, w x * G.dist x u)
    univ_nonempty
  refine ⟨u, fun v hadj => ?_⟩
  have hle := hu v (mem_univ v)
  have heq := cost_comparison ht w hadj
  have hb := (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic) hadj.symm
  have hpart : sideWeight G w u v + sideWeight G w v u = ∑ x, w x := by
    unfold sideWeight
    rw [← hb.compl_edgeSide ht.connected.preconnected, sum_add_sum_compl]
  omega

/-- A tree of maximum degree three has a nearly two-thirds-balanced edge when
each vertex has weight zero or one. The extra unit is needed for a ternary
branch at a vertex of positive weight. -/
theorem exists_balanced_edge (ht : G.IsTree) (w : V → ℕ) (hw : ∀ v, w v ≤ 1)
    (hdegree : ∀ v, G.degree v ≤ 3) (hpos : 1 < ∑ x, w x) :
    ∃ u v, G.Adj u v ∧ 3 * sideWeight G w u v ≤ 2 * (∑ x, w x) ∧
      3 * sideWeight G w v u ≤ 2 * (∑ x, w x) + 1 := by
  obtain ⟨u, hu⟩ := exists_centroid ht w
  have hsum := sum_sideWeight ht w u
  have hn : (G.neighborFinset u).Nonempty := by
    by_contra! hn
    rw [hn, sum_empty, zero_add] at hsum
    have := hw u
    omega
  obtain ⟨v, hv, hmax⟩ := exists_max_image (G.neighborFinset u) (sideWeight G w u) hn
  have hadj : G.Adj u v := (mem_neighborFinset G u v).mp hv
  have hcard : (G.neighborFinset u).card ≤ 3 := by simpa using hdegree u
  have hbound : (∑ z ∈ G.neighborFinset u, sideWeight G w u z) ≤ 3 * sideWeight G w u v := by
    calc
      _ ≤ ∑ _z ∈ G.neighborFinset u, sideWeight G w u v := sum_le_sum hmax
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hcard
  have hhalf := hu v hadj
  have hb := (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic) hadj.symm
  have hpart : sideWeight G w u v + sideWeight G w v u = ∑ x, w x := by
    unfold sideWeight
    rw [← hb.compl_edgeSide ht.connected.preconnected, sum_add_sum_compl]
  have := hw u
  exact ⟨u, v, hadj, by omega, by omega⟩

end FiveMinus.Miller
