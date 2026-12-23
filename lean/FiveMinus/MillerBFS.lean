module

public import FiveMinus.MillerTree
public import TauCeti.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! Breadth-first spanning trees and shortest paths for separator constructions. -/

namespace FiveMinus.Miller
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Every vertex other than the root has a neighbour one step nearer to it. -/
theorem exists_predecessor (hc : G.Connected) (r v : V) (hv : v ≠ r) :
    ∃ u, G.Adj v u ∧ G.dist u r + 1 = G.dist v r := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ u _ hadj q =>
    have hq : q.length = G.dist u r := length_eq_dist_of_subwalk hp
      ⟨Walk.cons hadj .nil, .nil, by simp⟩
    exact ⟨u, hadj, by rwa [Walk.length_cons, hq] at hp⟩

/-- Selecting one predecessor per vertex at positive distance gives a spanning
tree preserving the distances from the root. -/
theorem exists_bfs_tree (hc : G.Connected) (r : V) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, T.dist v r = G.dist v r := by
  choose p hAdj hdist using fun v : {v // v ≠ r} => exists_predecessor hc r v.val v.property
  let E : Set (Sym2 V) := Set.range (fun v : {v // v ≠ r} => s(v.val, p v))
  let T := SimpleGraph.fromEdgeSet E
  have he : E ⊆ G.edgeSet := by
    rintro _ ⟨v, rfl⟩
    exact hAdj v
  have hle : T ≤ G := by
    change fromEdgeSet E ≤ G
    rw [fromEdgeSet_le]
    exact Set.sdiff_subset.trans he
  have hedge (v : {v // v ≠ r}) : T.Adj v.val (p v) := by
    have : s(v.val, p v) ∈ T.edgeSet := by
      rw [show T.edgeSet = E from edgeSet_fromEdgeSet_of_subset he]
      exact ⟨v, rfl⟩
    exact this
  have hp (v : V) : ∃ q : T.Walk v r, q.length = G.dist v r := by
    induction v using (measure (fun v => G.dist v r)).wf.induction with
    | h v ih =>
      by_cases hv : v = r
      · subst v
        exact ⟨.nil, by simp⟩
      · let a : {v // v ≠ r} := ⟨v, hv⟩
        have hdec : G.dist (p a) r < G.dist v r := Nat.lt_of_succ_le (hdist a).le
        obtain ⟨q, hq⟩ := ih (p a) hdec
        exact ⟨.cons (hedge a) q, by rw [Walk.length_cons, hq, hdist a]⟩
  have hcon : T.Connected := by
    have : Nonempty V := ⟨r⟩
    exact ⟨fun u v => (hp u).choose.reachable.trans (hp v).choose.reachable.symm⟩
  have hcard : Nat.card T.edgeSet + 1 ≤ Nat.card V := by
    have hcard : Nat.card E ≤ Nat.card {v // v ≠ r} :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    rw [show T.edgeSet = E from edgeSet_fromEdgeSet_of_subset he]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq] at hcard
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  have ht : T.IsTree := isTree_iff_connected_and_card.mpr
    ⟨hcon, Nat.le_antisymm hcard hcon.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨T, hle, ht, fun v => ?_⟩
  obtain ⟨q, hq⟩ := hp v
  obtain ⟨t, htLen⟩ := hcon.exists_walk_length_eq_dist v r
  refine le_antisymm ((T.dist_le q).trans_eq hq) ?_
  exact (G.dist_le (t.mapLe hle)).trans_eq (by rw [Walk.length_mapLe, htLen])

omit [Fintype V] in
/-- The path between the endpoints of two rooted forest paths is obtained by
dropping their common prefix and joining the two remaining paths at their root. -/
theorem paths_from_common_ancestor (hG : G.IsAcyclic) {r u v : V}
    {p : G.Walk r u} {q : G.Walk r v} (hp : p.IsPath) (hq : q.IsPath) :
    ∃ (a : V) (p' : G.Walk a u) (q' : G.Walk a v),
      p'.IsSubwalk p ∧ q'.IsSubwalk q ∧ (p'.reverse.append q').IsPath := by
  induction p generalizing v with
  | nil => exact ⟨_, .nil, q, by simp, by simp, by simpa using hq⟩
  | @cons r x u hxp p ih =>
    cases q with
    | nil => exact ⟨r, .cons hxp p, .nil, by simp, by simp, by simpa using hp.reverse⟩
    | @cons _ y _ hyp q =>
      by_cases he : x = y
      · subst y
        obtain ⟨a, p', q', hp', hq', hpath⟩ := ih hp.of_cons hq.of_cons
        exact ⟨a, p', q', hp'.cons hxp, hq'.cons hyp, hpath⟩
      · refine ⟨r, .cons hxp p, .cons hyp q, by simp, by simp, ?_⟩
        apply (Walk.isPath_append _ _).mpr
        refine ⟨hp.reverse, hq.tail, ?_⟩
        intro w hw₁ hw₂
        have hw : w ∈ q.support := by simpa using hw₂
        have hrq : r ∉ q.support := (List.nodup_cons.mp hq.support_nodup).1
        have hrp : r ∉ p.support := (List.nodup_cons.mp hp.support_nodup).1
        have hwp : w ∈ p.support := by
          simp only [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hw₁
          exact hw₁.resolve_left (fun h => hrq (h ▸ hw))
        let p₀ := Walk.cons hxp (p.takeUntil w hwp)
        let q₀ := Walk.cons hyp (q.takeUntil w hw)
        have hp₀ : p₀.IsPath := (hp.of_cons.takeUntil hwp).cons
          (fun h => hrp (p.support_takeUntil_subset_support hwp h))
        have hq₀ : q₀.IsPath := (hq.of_cons.takeUntil hw).cons
          (fun h => hrq (q.support_takeUntil_subset_support hw h))
        have same := (hG.subsingleton_path r w).elim ⟨p₀, hp₀⟩ ⟨q₀, hq₀⟩
        exact he (by simpa [p₀, q₀] using congrArg (fun z : G.Path r w => z.val.snd) same)

omit [Fintype V] in
/-- The vertices on a shortest path occur in increasing distance order. -/
theorem geodesic_level {r v : V} {p : G.Walk r v} (hp : p.length = G.dist r v)
    {i : ℕ} (hi : i ≤ p.length) : G.dist (p.getVert i) r = i := by
  rw [dist_comm, ← length_eq_dist_of_subwalk hp (p.isSubwalk_take i)]
  simp [Nat.min_eq_left hi]

omit [Fintype V] in
/-- After dropping the first `i` edges of a shortest path every remaining
vertex is at distance at least `i` from the root. -/
theorem geodesic_drop_level {r v : V} {p : G.Walk r v} (hp : p.length = G.dist r v)
    {i : ℕ} (hi : i ≤ p.length) {x : V} (hx : x ∈ (p.drop i).support) : i ≤ G.dist x r := by
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.drop_getVert, geodesic_level hp (by rw [Walk.drop_length] at hj; omega)]
  omega

end FiveMinus.Miller
