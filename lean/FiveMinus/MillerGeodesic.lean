module

public import FiveMinus.MillerBFS
public import FiveMinus.MillerFundamental

@[expose] public section

/-! A balanced fundamental cycle can be rooted at the common ancestor of its ends. -/

namespace FiveMinus.Miller
open SimpleGraph PlaneMap
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] [Nonempty D] (M : RotationSystem D)

/-- The fundamental separator consists of an edge and two shortest paths from
one vertex. The reverse of the first path and the second path form a simple path. -/
theorem exists_geodesic_separator (hm : SimplePrimal M) (hs : M.Sphere)
    (htri : ∀ f, M.perimeter f ≤ 3) (w : M.Face → ℕ) (hw : ∀ f, w f ≤ 1)
    (hpos : 1 < ∑ f, w f) :
    ∃ (d : D) (a : M.Vertex) (S : Finset M.Face)
      (p : (primal M).Walk a (M.tail d)) (q : (primal M).Walk a (M.head d))
      (c : (primal M).Walk (M.head d) (M.head d)),
      c = .cons (show (primal M).Adj (M.tail d) (M.head d) from
        ⟨hm.no_loop d, d, rfl, rfl⟩).symm (p.reverse.append q) ∧
      c.IsCycle ∧ c.edgeSet = (boundary M S).edgeSet ∧
      p.length = (primal M).dist a (M.tail d) ∧ q.length = (primal M).dist a (M.head d) ∧
      3 * (∑ f ∈ S, w f) ≤ 2 * (∑ f, w f) + 1 ∧
      3 * (∑ f ∈ Sᶜ, w f) ≤ 2 * (∑ f, w f) + 1 := by
  let r := M.tail (Classical.choice (inferInstance : Nonempty D))
  obtain ⟨T, hle, ht, hdist⟩ := exists_bfs_tree (primal_connected M hs.1 hm) r
  obtain ⟨d, S, c, hc, he, _, hb₁, hb₂, t, ht'⟩ :=
    exists_fundamental_separator M hm hs hle ht htri w hw hpos
  obtain ⟨p, hp, hpLen⟩ := ht.connected.exists_path_of_dist r (M.tail d)
  obtain ⟨q, hq, hqLen⟩ := ht.connected.exists_path_of_dist r (M.head d)
  obtain ⟨a, p', q', hp', hq', hpath⟩ := paths_from_common_ancestor ht.isAcyclic hp hq
  have hqT : p'.reverse.append q' = t.val :=
    congrArg Subtype.val ((ht.isAcyclic.subsingleton_path (M.tail d) (M.head d)).elim
      ⟨p'.reverse.append q', hpath⟩ t)
  have hroot (v : M.Vertex) : T.dist r v = (primal M).dist r v := by
    rw [dist_comm (G := T), dist_comm (G := primal M), hdist]
  refine ⟨d, a, S, p'.mapLe hle, q'.mapLe hle, c, ?_, hc, he, ?_, ?_, hb₁, hb₂⟩
  · rw [ht', ← hqT, Walk.mapLe_append, Walk.reverse_mapLe]
  · have hpG : (p.mapLe hle).length = (primal M).dist r (M.tail d) := by
      rw [Walk.length_mapLe, hpLen, hroot]
    exact length_eq_dist_of_subwalk hpG (hp'.map (Hom.ofLE hle))
  · have hqG : (q.mapLe hle).length = (primal M).dist r (M.head d) := by
      rw [Walk.length_mapLe, hqLen, hroot]
    exact length_eq_dist_of_subwalk hqG (hq'.map (Hom.ofLE hle))

end FiveMinus.Miller
