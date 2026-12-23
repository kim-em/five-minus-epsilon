module

public import FiveMinus.MillerShortcut
public import FiveMinus.MillerSegments
public import FiveMinus.MillerGeodesic
public import FiveMinus.MillerRadius

@[expose] public section

/-! The edge set of a shortcut, accounted for by the two level boundaries and
the portions of the original separator inside the band. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap
open scoped BigOperators Classical

noncomputable section

variable {V : Type*} {G : SimpleGraph V}

/-- The edges of the two shortest paths in the band, including the edge
joining their far ends when the band reaches the last level. -/
def bandEdges {r u v : V} (p : G.Walk r u) (q : G.Walk r v) (a b : ℕ) : Set (Sym2 V) :=
  (segment p a b).edgeSet ∪ (segment q a b).edgeSet ∪
    (if b = q.length then {s(u,v)} else ∅)

theorem bandEdges_card_le {r u v : V} (p : G.Walk r u) (q : G.Walk r v) (a b : ℕ) :
    (bandEdges p q a b).ncard ≤ 2 * (b-a) + 1 := by
  have hlen {x y : V} (t : G.Walk x y) : t.edgeSet.ncard ≤ t.length := by
    rw [show t.edgeSet = (t.edges.toFinset : Set (Sym2 V)) by ext; simp, Set.ncard_coe_finset, ← Walk.length_edges]
    exact List.toFinset_card_le _
  have hp := (hlen (segment p a b)).trans (segment_length_le p a b)
  have hq := (hlen (segment q a b)).trans (segment_length_le q a b)
  have h := Set.ncard_union_le (segment p a b).edgeSet (segment q a b).edgeSet
  unfold bandEdges
  have h' := Set.ncard_union_le ((segment p a b).edgeSet ∪ (segment q a b).edgeSet)
    (if b = q.length then {s(u, v)} else ∅)
  have hlast : ((if b = q.length then {s(u, v)} else ∅) : Set (Sym2 V)).ncard ≤ 1 := by
    split <;> simp
  omega

theorem bandEdges_subset {r u v : V} (p : G.Walk r u) (q : G.Walk r v) (d : G.Adj u v)
    (a b : ℕ) : bandEdges p q a b ⊆ G.edgeSet := by
  unfold bandEdges
  refine Set.union_subset (Set.union_subset (segment p a b).edgeSet_subset_edgeSet
    (segment q a b).edgeSet_subset_edgeSet) ?_
  split
  · exact Set.singleton_subset_iff.mpr d
  · exact Set.empty_subset _

/-- Within the even shortcut boundary, the two path segments can be joined.
For two nonterminal levels, the first edges of both segments cross one
common distance cut. For a terminal level the paths meet or use the end edge. -/
theorem bandEdges_reachable [Fintype V] {H : SimpleGraph V} {r u v : V}
    (p : G.Walk r u) (q : G.Walk r v) (hp : p.length = G.dist r u) (hq : q.length = G.dist r v)
    (hLen : p.length ≤ q.length) (hadj : G.Adj u v)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.length)
    (hmin : bandEdges p q a b ⊆ H.edgeSet)
    (hmax : ∀ x y, H.Adj x y → G.dist x r ≠ G.dist y r → s(x,y) ∈ bandEdges p q a b)
    (heven : ∀ v, Even (H.degree v)) :
    ∀ x y, s(x,y) ∈ bandEdges p q a b → H.Reachable (q.getVert a) x := by
  have hqseg (e : Sym2 V) (he : e ∈ (segment q a b).edges) : e ∈ H.edgeSet := hmin (.inl (.inr he))
  have hpseg (e : Sym2 V) (he : e ∈ (segment p a b).edges) : e ∈ H.edgeSet := hmin (.inl (.inl he))
  let p' := (segment p a b).transfer H hpseg
  let q' := (segment q a b).transfer H hqseg
  have endEdge (hb' : b = q.length) : H.Adj u v := by
    apply hmin (a := s(u, v))
    exact .inr (by simp [hb'])
  have endQ (hb' : b = q.length) : H.Reachable (q.getVert a) v := by
    have h := q'.reachable
    rwa [segment_end q hab.le, hb', Walk.getVert_length] at h
  have connect : H.Reachable (q.getVert a) (p.getVert a) := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb' : b = q.length
    · have h := p'.reachable
      have hpLen : p.length ≤ b := hLen.trans_eq hb'.symm
      rw [segment_end p hab.le, Walk.getVert_of_length_le p hpLen] at h
      exact (endQ hb').trans ((endEdge hb').reachable.symm.trans h.symm)
    · have hd := hadj.diff_dist_adj (u := r)
      have hpa : a < p.length := by rw [← hp, ← hq] at hd; omega
      have hqa : a < q.length := hab.trans_le hb
      have h₁ : H.Adj (q.getVert a) (q.getVert (a+1)) :=
        hmin (.inl (.inr ((segment_edge_iff hab.le).mpr ⟨a, le_rfl, hab, hqa, rfl⟩)))
      let U : Set V := {x | G.dist x r ≤ a}
      have hqaIn : q.getVert a ∈ U := (geodesic_level hq hqa.le).le
      have hqaOut : q.getVert (a+1) ∉ U := by
        change ¬G.dist (q.getVert (a+1)) r ≤ a
        rw [geodesic_level hq hqa]
        omega
      have hpaOut : p.getVert (a+1) ∉ U := by
        change ¬G.dist (p.getVert (a+1)) r ≤ a
        rw [geodesic_level hp hpa]
        omega
      apply two_crossing_edges_reachable heven U h₁ hqaIn hqaOut hpaOut
      intro x y hadj' hx hy
      have hx' : G.dist x r ≤ a := hx
      have hy' : a < G.dist y r := Nat.lt_of_not_ge hy
      have hne : G.dist x r ≠ G.dist y r := by omega
      have he : s(x,y) ∈ bandEdges p q a b := hmax x y hadj' hne
      simp only [bandEdges, ite_eq_right hb', Set.union_empty, Set.mem_union] at he
      have index {v' : V} (t : G.Walk r v') (ht : t.length = G.dist r v')
          (he : s(x,y) ∈ (segment t a b).edgeSet) : s(x,y) = s(t.getVert a, t.getVert (a+1)) := by
        obtain ⟨i, hi, hbi, hil, heq⟩ := (segment_edge_iff hab.le).mp he
        have hi₁ := geodesic_level ht hil.le
        have hi₂ := geodesic_level ht (show i+1 ≤ t.length from hil)
        rcases Sym2.eq_iff.mp heq with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h] at hi₁
          have ha' : i = a := by omega
          exact ha' ▸ heq.symm
        · rw [h] at hi₁
          rw [h'] at hi₂
          omega
      exact he.elim (fun h => .inr (index p hp h)) (fun h => .inl (index q hq h))
  intro x y he
  rcases he with (he | he) | he
  · have h : s(x,y) ∈ p'.edges := by
      simpa only [p', Walk.edges_transfer] using (show s(x,y) ∈ (segment p a b).edges from he)
    exact connect.trans (p'.takeUntil x (p'.fst_mem_support_of_mem_edges h)).reachable
  · have h : s(x,y) ∈ q'.edges := by
      simpa only [q', Walk.edges_transfer] using (show s(x,y) ∈ (segment q a b).edges from he)
    exact (q'.takeUntil x (q'.fst_mem_support_of_mem_edges h)).reachable
  · by_cases hb' : b = q.length
    · rw [ite_eq_left hb', Set.mem_singleton_iff] at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (endQ hb').trans (endEdge hb').reachable.symm
      · exact endQ hb'
    · simp [hb'] at he

private theorem arm_edge_at_vertex {r v x : V} {p : G.Walk r v} (hp : p.length = G.dist r v)
    (hx : x ∈ p.support) : p.getVert (G.dist x r) = x ∧ G.dist x r ≤ p.length := by
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have h := geodesic_level hp hil
  rw [hi] at h
  exact ⟨h.symm ▸ hi, h.symm ▸ hil⟩

private theorem arm_previous_edge {r v x : V} {p : G.Walk r v} (hp : p.length = G.dist r v)
    (hx : x ∈ p.support) (hxr : 0 < G.dist x r) :
    ∃ y, s(x,y) ∈ p.edgeSet ∧ G.dist y r < G.dist x r := by
  obtain ⟨he, hlen⟩ := arm_edge_at_vertex hp hx
  let i := G.dist x r - 1
  have hi : i + 1 = G.dist x r := by omega
  have hil : i < p.length := by omega
  refine ⟨p.getVert i, (p.mk_mem_edges_iff_exists).mpr ⟨i, hil, ?_⟩, ?_⟩
  · rw [hi, he, Sym2.eq_swap]
  · rw [geodesic_level hp hil.le]
    omega

private theorem arm_next_edge {r v x : V} {p : G.Walk r v} (hp : p.length = G.dist r v)
    (hx : x ∈ p.support) : x = v ∨ ∃ y, s(x,y) ∈ p.edgeSet ∧ G.dist x r < G.dist y r := by
  obtain ⟨he, hlen⟩ := arm_edge_at_vertex hp hx
  rcases lt_or_eq_of_le hlen with h | h
  · let i := G.dist x r
    refine .inr ⟨p.getVert (i+1), (p.mk_mem_edges_iff_exists).mpr ⟨i, h, ?_⟩, ?_⟩
    · rw [he]
    · rw [geodesic_level hp h]
      omega
  · exact .inl (he.symm.trans (h ▸ p.getVert_length))

private theorem arm_support_of_segment_edge {r v : V} {p : G.Walk r v}
    {a b : ℕ} (hab : a ≤ b) {x y : V} (he : s(x,y) ∈ (segment p a b).edgeSet) : x ∈ p.support := by
  obtain ⟨i, _, _, hi, heq⟩ := (segment_edge_iff hab).mp he
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
  · exact h ▸ p.getVert_mem_support i
  · exact h ▸ p.getVert_mem_support (i+1)

theorem band_graph_degree_on_level [Fintype V] {r u v : V}
    (p : G.Walk r u) (q : G.Walk r v) (hp : p.length = G.dist r u) (hq : q.length = G.dist r v)
    (hLen : p.length ≤ q.length) (hadj : G.Adj u v)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.length) {C : SimpleGraph V}
    (hC : C.edgeSet = {s(u,v)} ∪ p.edgeSet ∪ q.edgeSet) (hdeg : ∀ x, C.degree x ≤ 2)
    {x : V} (hx : (0 < a ∧ G.dist x r = a) ∨ (b < q.length ∧ G.dist x r = b)) :
    (fromEdgeSet (bandEdges p q a b)).degree x ≤ 1 := by
  let P := fromEdgeSet (bandEdges p q a b)
  have hE : P.edgeSet = bandEdges p q a b := edgeSet_fromEdgeSet_of_subset (bandEdges_subset p q hadj a b)
  have hle : P ≤ C := by
    rw [← edgeSet_subset_edgeSet, hE, hC]
    rintro e ((h | h) | h)
    · exact .inl (.inr (((Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)).edges_subset h))
    · exact .inr (((Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)).edges_subset h)
    · by_cases hi : b = q.length
      · exact .inl (.inl (by simpa [hi] using h))
      · simp [hi] at h
  have hdist (e : Sym2 V) (he : e ∈ bandEdges p q a b) {x y : V} (hxy : e = s(x,y)) :
      (a ≤ G.dist x r ∧ G.dist x r ≤ b) ∧ (a ≤ G.dist y r ∧ G.dist y r ≤ b) := by
    subst e
    rcases he with (he | he) | he
    · rcases segment_edge_levels hp hab.le he with h | h <;> omega
    · rcases segment_edge_levels hq hab.le he with h | h <;> omega
    · by_cases h : b = q.length
      · have heq : s(x,y) = s(u,v) := by simpa [h] using he
        have hdiff := hadj.diff_dist_adj (u := r)
        rw [← hp, ← hq] at hdiff
        have hu : G.dist u r = p.length := (SimpleGraph.dist_comm (G := G)).trans hp.symm
        have hv : G.dist v r = q.length := (SimpleGraph.dist_comm (G := G)).trans hq.symm
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · simp [h] at he
  by_cases hP : x ∈ P.support
  · obtain ⟨y, hy⟩ := hP
    have he : s(x,y) ∈ bandEdges p q a b := hE ▸ (show s(x,y) ∈ P.edgeSet from hy)
    have hxPath : x ∈ p.support ∨ x ∈ q.support := by
      rcases he with (he | he) | he
      · exact .inl (arm_support_of_segment_edge hab.le he)
      · exact .inr (arm_support_of_segment_edge hab.le he)
      · by_cases h : b = q.length
        · have heq : s(x,y) = s(u,v) := by simpa [h] using he
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl p.end_mem_support
          · exact .inr q.end_mem_support
        · simp [h] at he
    have hout : ∃ z, C.Adj x z ∧ ¬ P.Adj x z := by
      rcases hx with ⟨ha, ha'⟩ | ⟨hb', hb''⟩
      · have hpos : 0 < G.dist x r := ha' ▸ ha
        have hout' : ∃ z, s(x,z) ∈ {s(u,v)} ∪ p.edgeSet ∪ q.edgeSet ∧ G.dist z r < G.dist x r := hxPath.elim
          (fun h => (arm_previous_edge hp h hpos).imp fun _ ⟨h, h'⟩ => ⟨Or.inl (.inr h), h'⟩)
          (fun h => (arm_previous_edge hq h hpos).imp fun _ ⟨h, h'⟩ => ⟨Or.inr h, h'⟩)
        obtain ⟨z, hz, hz'⟩ := hout'
        refine ⟨z, (show s(x,z) ∈ C.edgeSet from hC.symm ▸ hz), fun hzP => ?_⟩
        have h := (hdist _ (hE ▸ (show s(x,z) ∈ P.edgeSet from hzP)) rfl).2.1
        omega
      · have hnext : ∃ z, s(x,z) ∈ {s(u,v)} ∪ p.edgeSet ∪ q.edgeSet ∧ G.dist x r < G.dist z r := by
          rcases hxPath with hxp | hxq
          · rcases arm_next_edge hp hxp with rfl | ⟨z, hz, hz'⟩
            · refine ⟨v, Or.inl (Or.inl rfl), ?_⟩
              rwa [SimpleGraph.dist_comm (u := v), ← hq, hb'']
            · exact ⟨z, Or.inl (Or.inr hz), hz'⟩
          · rcases arm_next_edge hq hxq with rfl | ⟨z, hz, hz'⟩
            · rw [SimpleGraph.dist_comm, ← hq] at hb''
              omega
            · exact ⟨z, Or.inr hz, hz'⟩
        obtain ⟨z, hz, hz'⟩ := hnext
        refine ⟨z, (show s(x,z) ∈ C.edgeSet from hC.symm ▸ hz), fun hzP => ?_⟩
        have h := (hdist _ (hE ▸ (show s(x,z) ∈ P.edgeSet from hzP)) rfl).2.2
        omega
    obtain ⟨z, hz, hz'⟩ := hout
    have hstrict : P.neighborSet x ⊂ C.neighborSet x :=
      (neighborSet_mono hle x).ssubset_of_ne (fun h => hz' (show z ∈ P.neighborSet x from h.symm ▸ hz))
    have hlt := Set.ncard_lt_ncard hstrict (C.neighborSet x).toFinite
    rw [ncard_neighborSet, ncard_neighborSet] at hlt
    have := hdeg x
    exact Nat.le_of_lt_succ (hlt.trans_le this)
  · have h : P.degree x = 0 := Nat.eq_zero_of_not_pos fun h => hP ((P.degree_pos_iff_mem_support x).mp h)
    exact h.le.trans (by decide)

section Map

variable {D : Type*} [Fintype D] (M : RotationSystem D)
  (hm : SimplePrimal M) (htri : ∀ f, M.perimeter f ≤ 3)
  {r u v : M.Vertex} (outerDart : D) (houter : M.tail outerDart = v)
  (p : (primal M).Walk r u) (q : (primal M).Walk r v)

include houter in
private theorem band_geodesic_edge_iff {x : M.Vertex} (t : (primal M).Walk r x)
    (ht : t.length = (primal M).dist r x) (z : (primal M).Walk x v)
    (hz : ∀ y ∈ z.support, t.length ≤ (primal M).dist y r)
    {i : ℕ} (hi : i < t.length) (d : D)
    (hed : s(t.getVert i, t.getVert (i+1)) = s(M.tail d, M.head d)) (a b : ℕ) :
    let A := levelFaces M hm htri r outerDart a
    let B := levelFaces M hm htri r outerDart b
    M.face d ∈ B \ A ∧ M.face (M.rev d) ∈ B \ A ↔ a ≤ i ∧ i < b := by
  let z' := z.copy rfl houter.symm
  have hz' (y : M.Vertex) (hy : y ∈ z'.support) : t.length ≤ (primal M).dist y r := hz y (by simpa [z'] using hy)
  let A := levelFaces M hm htri r outerDart a
  let B := levelFaces M hm htri r outerDart b
  change M.face d ∈ B \ A ∧ M.face (M.rev d) ∈ B \ A ↔ _
  have hdir (e : D) (he : M.tail e = t.getVert i) (he' : M.head e = t.getVert (i+1)) :
      M.face e ∈ B \ A ∧ M.face (M.rev e) ∈ B \ A ↔ a ≤ i ∧ i < b := by
    obtain ⟨h₁, h₂⟩ := geodesic_arm_edge_faces M hm htri r outerDart t ht z' hz' hi he he' a
    obtain ⟨h₃, h₄⟩ := geodesic_arm_edge_faces M hm htri r outerDart t ht z' hz' hi he he' b
    change M.face e ∈ A ↔ _ at h₁
    change M.face (M.rev e) ∈ A ↔ _ at h₂
    change M.face e ∈ B ↔ _ at h₃
    change M.face (M.rev e) ∈ B ↔ _ at h₄
    simp only [Set.mem_sdiff, h₁, h₂, h₃, h₄, not_lt, and_self, and_comm]
  rcases Sym2.eq_iff.mp hed with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact hdir d h.symm (by simpa using h'.symm)
  · have h'₁ : M.head (M.rev d) = t.getVert (i+1) := by
      change M.tail (M.rev (M.rev d)) = t.getVert (i+1)
      rw [M.rev_invol]; exact h'.symm
    have he := hdir (M.rev d) h.symm h'₁
    change M.face (M.rev d) ∈ B \ A ∧ M.face (M.rev (M.rev d)) ∈ B \ A ↔ _ at he
    rw [M.rev_invol, and_comm] at he
    exact he

include houter in
private theorem band_last_edge_iff {a b : ℕ} (ha : a < q.length) (hb : b ≤ q.length)
    (hq : q.length = (primal M).dist r v) (d : D)
    (hed : s(u,v) = s(M.tail d, M.head d)) :
    let A := levelFaces M hm htri r outerDart a
    let B := levelFaces M hm htri r outerDart b
    M.face d ∈ B \ A ∧ M.face (M.rev d) ∈ B \ A ↔ b = q.length := by
  have hh : (primal M).dist (M.tail outerDart) r = q.length := by rw [houter, SimpleGraph.dist_comm, hq]
  have hdir (e : D) (he : M.head e = v) :
      M.face e ∈ levelFaces M hm htri r outerDart b \ levelFaces M hm htri r outerDart a ∧
      M.face (M.rev e) ∈ levelFaces M hm htri r outerDart b \ levelFaces M hm htri r outerDart a ↔
      b = q.length := by
    let t : (primal M).Walk (M.head e) (M.tail outerDart) := Walk.nil.copy he.symm houter.symm
    have ht {k : ℕ} (hk : k < q.length) (x : M.Vertex) (hx : x ∈ t.support) :
        k < (primal M).dist x r := by
      have hx' : x = v := by simpa [t] using hx
      rwa [hx', SimpleGraph.dist_comm, ← hq]
    obtain ⟨ha₁, ha₂⟩ := edge_faces_outside_level M hm htri r outerDart t (ht ha)
    constructor
    · intro h
      by_contra hne
      exact (edge_faces_outside_level M hm htri r outerDart t (ht (lt_of_le_of_ne hb hne))).1 h.1.1
    · intro heq
      have hfull : levelFaces M hm htri r outerDart b = Set.univ := by
        rw [heq, ← hh]
        exact levelFaces_full M hm htri r outerDart (hh ▸ (Nat.zero_lt_of_lt ha))
      simp [hfull, ha₁, ha₂]
  rcases Sym2.eq_iff.mp hed with ⟨_, h⟩ | ⟨_, h⟩
  · exact hdir d h.symm
  · have he : M.head (M.rev d) = v := by
      change M.tail (M.rev (M.rev d)) = v
      rw [M.rev_invol]; exact h.symm
    have hh' := hdir (M.rev d) he
    rw [M.rev_invol, and_comm] at hh'
    exact hh'

include houter in
/-- Of the original boundary edges, those in the band are exactly the two
path segments and possibly the edge joining the far ends. -/
theorem band_darts_iff (hp : p.length = (primal M).dist r u) (hq : q.length = (primal M).dist r v)
    (hLen : p.length ≤ q.length) (hadj : (primal M).Adj u v)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.length)
    {S : Set M.Face} (hbase : (boundary M S).edgeSet = {s(u,v)} ∪ p.edgeSet ∪ q.edgeSet)
    (d : D) :
    let A := levelFaces M hm htri r outerDart a
    let B := levelFaces M hm htri r outerDart b
    s(M.tail d, M.head d) ∈ bandEdges p q a b ↔
      (boundary M S).Adj (M.tail d) (M.head d) ∧
      M.face d ∈ B \ A ∧ M.face (M.rev d) ∈ B \ A := by
  let e := s(M.tail d, M.head d)
  let A := levelFaces M hm htri r outerDart a
  let B := levelFaces M hm htri r outerDart b
  change e ∈ bandEdges p q a b ↔ e ∈ (boundary M S).edgeSet ∧ M.face d ∈ B \ A ∧ M.face (M.rev d) ∈ B \ A
  rw [hbase]
  have tmem (x : M.Vertex) (hx : x ∈ hadj.toWalk.support) : p.length ≤ (primal M).dist x r := by
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hp.le.trans_eq SimpleGraph.dist_comm
    · exact (hLen.trans hq.le).trans_eq SimpleGraph.dist_comm
  have tnil (x : M.Vertex) (hx : x ∈ (Walk.nil : (primal M).Walk v v).support) :
      q.length ≤ (primal M).dist x r := by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact hx.symm ▸ hq.le.trans_eq SimpleGraph.dist_comm
  let P (i : ℕ) (hi : i < p.length) (he : s(p.getVert i, p.getVert (i+1)) = e) :=
    band_geodesic_edge_iff M hm htri outerDart houter p hp hadj.toWalk tmem hi d he a b
  let Q (i : ℕ) (hi : i < q.length) (he : s(q.getVert i, q.getVert (i+1)) = e) :=
    band_geodesic_edge_iff M hm htri outerDart houter q hq .nil tnil hi d he a b
  let K (he : s(u,v) = e) := band_last_edge_iff M hm htri outerDart houter q
    (hab.trans_le hb) hb hq d he
  constructor
  · rintro ((hp' | hq') | hlast)
    · obtain ⟨i, ha, hb', hi, he⟩ := (segment_edge_iff hab.le).mp hp'
      exact ⟨Or.inl (Or.inr ((p.mk_mem_edges_iff_exists).mpr ⟨i, hi, he⟩)), (P i hi he).mpr ⟨ha, hb'⟩⟩
    · obtain ⟨i, ha, hb', hi, he⟩ := (segment_edge_iff hab.le).mp hq'
      exact ⟨Or.inr ((q.mk_mem_edges_iff_exists).mpr ⟨i, hi, he⟩), (Q i hi he).mpr ⟨ha, hb'⟩⟩
    · by_cases h : b = q.length
      · rw [ite_eq_left h, Set.mem_singleton_iff] at hlast
        exact ⟨Or.inl (Or.inl hlast), (K hlast.symm).mpr h⟩
      · simp [h] at hlast
  · rintro ⟨(he | hp') | hq', hs⟩
    · have he' : e = s(u,v) := he
      exact Or.inr (by simp [(K he'.symm).mp hs, he'])
    · obtain ⟨i, hi, he⟩ := (p.mk_mem_edges_iff_exists).mp hp'
      obtain ⟨ha, hb'⟩ := (P i hi he).mp hs
      exact Or.inl (Or.inl ((segment_edge_iff hab.le).mpr ⟨i, ha, hb', hi, he⟩))
    · obtain ⟨i, hi, he⟩ := (q.mk_mem_edges_iff_exists).mp hq'
      obtain ⟨ha, hb'⟩ := (Q i hi he).mp hs
      exact Or.inl (Or.inr ((segment_edge_iff hab.le).mpr ⟨i, ha, hb', hi, he⟩))

include houter in
/-- All edges of the initial separator within the band are used in the
shortcut. The only additional edges come from the level boundaries. -/
theorem shortcut_edge_accounting (hp : p.length = (primal M).dist r u) (hq : q.length = (primal M).dist r v)
    (hLen : p.length ≤ q.length) (hadj : (primal M).Adj u v)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.length)
    {S : Set M.Face} (hbase : (boundary M S).edgeSet = {s(u,v)} ∪ p.edgeSet ∪ q.edgeSet)
    (mergeInner : Bool) :
    let A := levelFaces M hm htri r outerDart a
    let B := levelFaces M hm htri r outerDart b
    let J := boundary M (shortcutRegion M A B S mergeInner)
    bandEdges p q a b ⊆ J.edgeSet ∧
      J.edgeSet ⊆ bandEdges p q a b ∪ ((boundary M A).edgeSet ∪ (boundary M B).edgeSet) := by
  let A := levelFaces M hm htri r outerDart a
  let B := levelFaces M hm htri r outerDart b
  let J := boundary M (shortcutRegion M A B S mergeInner)
  have hchar := band_darts_iff M hm htri outerDart houter p q hp hq hLen hadj hab hb hbase
  refine ⟨?_, ?_⟩
  · intro e
    refine e.inductionOn fun x y he => ?_
    have hpq : bandEdges p q a b ⊆ (primal M).edgeSet := bandEdges_subset p q hadj a b
    obtain ⟨_, d, rfl, rfl⟩ := show (primal M).Adj x y from hpq he
    obtain ⟨hc, h₁, h₂⟩ := (hchar d).mp he
    exact shortcut_dart_of_band M hm mergeInner d h₁ h₂ hc
  · intro e
    refine e.inductionOn fun x y he => ?_
    obtain ⟨_, d, rfl, rfl, he'⟩ := show J.Adj x y from he
    rcases shortcut_dart_support M hm mergeInner d (show J.Adj (M.tail d) (M.head d) from he) with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl ((hchar d).mpr h)

private theorem degree_of_cycle_boundary {x : M.Vertex} {c : (primal M).Walk x x}
    (hc : c.IsCycle) {A : SimpleGraph M.Vertex} (he : c.edgeSet = A.edgeSet) (z : M.Vertex) :
    A.degree z ≤ 2 := by
  have hcyc := hc.isCycles_spanningCoe_toSubgraph
  have heq : c.toSubgraph.spanningCoe = A := by
    apply edgeSet_inj.mp
    rwa [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
  rw [heq] at hcyc
  by_cases hz : (A.neighborSet z).Nonempty
  · have h := hcyc hz
    rw [ncard_neighborSet] at h
    exact h.le
  · exact (Nat.eq_zero_of_not_pos (fun h => hz ((A.degree_pos_iff_mem_support z).mp h))).le.trans (by decide)

private theorem neighbor_bound_of_sup {V : Type*} [Fintype V] {A B H : SimpleGraph V}
    (h : H ≤ A ⊔ B) (x : V) : H.degree x ≤ A.degree x + B.degree x := by
  have hsub : H.neighborSet x ⊆ A.neighborSet x ∪ B.neighborSet x := fun y hy =>
    (sup_adj _ _ _ _).mp (h hy)
  have h' := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  simpa only [ncard_neighborSet] using h'

set_option maxHeartbeats 1800000 in
include houter in
/-- The shortcut for a nonempty band has a single simple boundary cycle. -/
theorem shortcut_cycle (hsphere : M.Sphere) (hp : p.length = (primal M).dist r u)
    (hq : q.length = (primal M).dist r v) (hLen : p.length ≤ q.length) (hadj : (primal M).Adj u v)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.length) {S : Set M.Face}
    {z : M.Vertex} {c : (primal M).Walk z z} (hc : c.IsCycle)
    (hcSet : c.edgeSet = (boundary M S).edgeSet)
    (hbase : (boundary M S).edgeSet = {s(u,v)} ∪ p.edgeSet ∪ q.edgeSet)
    (mergeInner : Bool) :
    let A := levelFaces M hm htri r outerDart a
    let B := levelFaces M hm htri r outerDart b
    let J := boundary M (shortcutRegion M A B S mergeInner)
    ∃ (z' : M.Vertex) (c' : (primal M).Walk z' z'), c'.IsCycle ∧ c'.edgeSet = J.edgeSet ∧
      c'.length ≤ (boundary M A).edgeSet.ncard + (boundary M B).edgeSet.ncard + 2*(b-a)+1 := by
  let A := levelFaces M hm htri r outerDart a
  let B := levelFaces M hm htri r outerDart b
  let I := boundary M A
  let O := boundary M B
  let J := boundary M (shortcutRegion M A B S mergeInner)
  let P := fromEdgeSet (bandEdges p q a b)
  have hE : P.edgeSet = bandEdges p q a b := edgeSet_fromEdgeSet_of_subset (bandEdges_subset p q hadj a b)
  obtain ⟨hsub, hcover⟩ := shortcut_edge_accounting M hm htri outerDart houter p q hp hq hLen hadj
    hab hb hbase mergeInner
  have hsubP : P ≤ J := by rwa [← edgeSet_subset_edgeSet, hE]
  have hcoverP : J ≤ P ⊔ (I ⊔ O) := by rwa [← edgeSet_subset_edgeSet, edgeSet_sup, edgeSet_sup, hE]
  have hh : (primal M).dist (M.tail outerDart) r = q.length := by rw [houter, SimpleGraph.dist_comm, hq]
  have hlevel (k : ℕ) (hk : k ≤ q.length) (hkAB : k = a ∨ k = b) :
      let L := boundary M (levelFaces M hm htri r outerDart k)
      (∀ x ∈ L.support, 0 < k ∧ k < q.length ∧ (primal M).dist x r = k) ∧
      (∀ x, L.degree x ≤ 2) ∧
      (L = ⊥ ∨ ∃ (x : M.Vertex) (c₀ : L.Walk x x), c₀.IsCycle ∧ c₀.edgeSet = L.edgeSet ∧
        ∃ x, x ∈ P.support ∧ x ∈ L.support) := by
    let L := boundary M (levelFaces M hm htri r outerDart k)
    change (∀ x ∈ L.support, _) ∧ (∀ x, L.degree x ≤ _) ∧
      (L = ⊥ ∨ ∃ (x : M.Vertex) (c₀ : L.Walk x x), _)
    by_cases hk' : 0 < k ∧ k < q.length
    · have ht : 0 < k ∧ k < (primal M).dist (M.tail outerDart) r := hh.symm ▸ hk'
      have hf : M.face outerDart ∉ nearFaces M r k := fun h => (dist_le_of_near_face M hm htri r h).not_gt ht.2
      have heq : levelFaces M hm htri r outerDart k = filledLevel M r hf :=
        levelFaces_inner M hm htri r outerDart ht
      have : Nonempty D := ⟨outerDart⟩
      obtain ⟨x, c₀, hc₀, he₀⟩ := filledLevel_cycle M hm hsphere r hk'.1 hf
      have he : c₀.edgeSet = L.edgeSet := by simpa only [L, heq] using he₀
      have htrans : ∀ e ∈ c₀.edges, e ∈ L.edgeSet := fun _ h => he ▸ (show _ ∈ c₀.edgeSet from h)
      refine ⟨?_, degree_of_cycle_boundary M hc₀ he, .inr ⟨x, c₀.transfer L htrans,
        hc₀.transfer htrans, (Walk.edgeSet_transfer _ htrans).trans he, q.getVert k, ?_, ?_⟩⟩
      · rintro y ⟨v', hadj'⟩
        have h' : L.Adj y v' := hadj'
        have h : (boundary M (filledLevel M r hf)).Adj y v' := by simpa only [L, heq] using h'
        exact ⟨hk'.1, hk'.2, (boundary_filledLevel_distance M hm htri r hf h).1⟩
      · rcases hkAB with rfl | rfl
        · have he' : s(q.getVert k, q.getVert (k+1)) ∈ (segment q k b).edgeSet :=
            (segment_edge_iff hab.le).mpr ⟨k, le_rfl, hab, hk'.2, rfl⟩
          have hmem : s(q.getVert k, q.getVert (k+1)) ∈ P.edgeSet := hE.symm ▸
            (show _ ∈ bandEdges p q k b from .inl (.inr he'))
          exact ⟨q.getVert (k+1), hmem⟩
        · have hprev : k - 1 + 1 = k := by omega
          have he' : s(q.getVert k, q.getVert (k-1)) ∈ (segment q a k).edgeSet :=
            (segment_edge_iff hab.le).mpr ⟨k-1, by omega, by omega, by omega, by rw [hprev, Sym2.eq_swap]⟩
          have hmem : s(q.getVert k, q.getVert (k-1)) ∈ P.edgeSet := hE.symm ▸
            (show _ ∈ bandEdges p q a k from .inl (.inr he'))
          exact ⟨q.getVert (k-1), hmem⟩
      · have hprev : k - 1 + 1 = k := by omega
        have hadj₁ : (primal M).Adj (q.getVert (k-1)) (q.getVert k) := by
          simpa only [hprev] using q.adj_getVert_succ (i := k-1) (by omega)
        obtain ⟨_, d₁, hd₁, hd₁'⟩ := hadj₁
        obtain ⟨_, d₂, hd₂, hd₂'⟩ := show (primal M).Adj (q.getVert k) (q.getVert (k+1)) from
          q.adj_getVert_succ hk'.2
        have hsmall : (primal M).dist (M.tail d₁) r < k := by
          rw [hd₁, geodesic_level hq (by omega)]
          omega
        have hd₁Inside := (edge_faces_in_level M hm htri r outerDart hsmall).2
        let t := (Walk.nil : (primal M).Walk v v).copy rfl houter.symm
        have hnil (y : M.Vertex) (hy : y ∈ t.support) : q.length ≤ (primal M).dist y r := by
          rw [show y = v by simpa [t] using hy, SimpleGraph.dist_comm, ← hq]
        have hd₂Outside := (geodesic_arm_edge_faces M hm htri r outerDart q hq t hnil hk'.2 hd₂ hd₂' k).1
        have hcut' := boundary_vertex_of_incident_faces M hm (levelFaces M hm htri r outerDart k)
          (a := M.rev d₁) (b := d₂) (hd₁'.trans hd₂.symm) hd₁Inside (fun h => (lt_irrefl k) (hd₂Outside.mp h))
        exact hd₁' ▸ hcut'
    · have hk0 : k = 0 ∨ k = q.length := by omega
      have hbot : L = ⊥ := by
        ext x y
        rcases hk0 with rfl | rfl
        · simp [L, boundary]
        · have hkpos : 0 < q.length := Nat.zero_lt_of_lt hab |>.trans_le hb
          have hfull := levelFaces_full M hm htri r outerDart (hh.symm ▸ hkpos)
          simp [L, ← hh, hfull, boundary]
      refine ⟨?_, ?_, .inl hbot⟩
      · rw [hbot]
        simp
      · rw [hbot]
        simp
  have hi := hlevel a (hab.le.trans hb) (.inl rfl)
  have ho := hlevel b hb (.inr rfl)
  have hdis : Disjoint I.support O.support := Set.disjoint_left.mpr fun x hx hy =>
    (ne_of_lt hab) ((hi.1 x hx).2.2.symm.trans (ho.1 x hy).2.2)
  have heven := boundary_even M hm (shortcutRegion M A B S mergeInner)
  have hdeg (x : M.Vertex) : J.degree x ≤ 3 := by
    have hdeg' : J.degree x ≤ P.degree x + (I ⊔ O).degree x := by
      simpa only [← ncard_neighborSet] using neighbor_bound_of_sup hcoverP x
    have hdeg'' : (I ⊔ O).degree x ≤ I.degree x + O.degree x := by
      simpa only [← ncard_neighborSet] using neighbor_bound_of_sup (le_refl (I ⊔ O)) x
    have hPb : P.degree x ≤ 2 := by
      have hbnd : P ≤ boundary M S := by
        rw [← edgeSet_subset_edgeSet, hE, hbase]
        rintro e ((hp' | hq') | he')
        · exact .inl (.inr (((Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)).edges_subset hp'))
        · exact .inr (((Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)).edges_subset hq')
        · by_cases h : b = q.length
          · exact .inl (.inl (by simpa [h] using he'))
          · simp [h] at he'
      have hh := Set.ncard_le_ncard (neighborSet_mono hbnd x)
      rw [ncard_neighborSet, ncard_neighborSet] at hh
      exact hh.trans (degree_of_cycle_boundary M hc hcSet x)
    by_cases hx : x ∈ I.support ∨ x ∈ O.support
    · have h₁ : P.degree x ≤ 1 := by
        rw [← ncard_neighborSet]
        have hbound := band_graph_degree_on_level p q hp hq hLen hadj hab hb hbase
          (degree_of_cycle_boundary M hc hcSet) (x := x) (by
          rcases hx with hx | hx
          · exact .inl ⟨(hi.1 x hx).1, (hi.1 x hx).2.2⟩
          · exact .inr (ho.1 x hx).2)
        rwa [← ncard_neighborSet] at hbound
      rcases hx with hx | hx
      · have hz : O.degree x = 0 := Nat.eq_zero_of_not_pos fun h => Set.disjoint_left.mp hdis hx
          ((O.degree_pos_iff_mem_support x).mp h)
        have hI : I.degree x ≤ 2 := by
          simpa only [← ncard_neighborSet, I, A] using hi.2.1 x
        omega
      · have hz : I.degree x = 0 := Nat.eq_zero_of_not_pos fun h => Set.disjoint_left.mp hdis
          ((I.degree_pos_iff_mem_support x).mp h) hx
        have hO : O.degree x ≤ 2 := by
          simpa only [← ncard_neighborSet, O, B] using ho.2.1 x
        omega
    · have hz₁ : I.degree x = 0 := Nat.eq_zero_of_not_pos fun h => hx (.inl ((I.degree_pos_iff_mem_support x).mp h))
      have hz₂ : O.degree x = 0 := Nat.eq_zero_of_not_pos fun h => hx (.inr ((O.degree_pos_iff_mem_support x).mp h))
      omega
  have hqAdj : P.Adj (q.getVert a) (q.getVert (a+1)) := by
    rw [← mem_edgeSet, hE]
    exact .inl (.inr ((segment_edge_iff hab.le).mpr ⟨a, le_rfl, hab, hab.trans_le hb, rfl⟩))
  have hreach (x : M.Vertex) (hx : x ∈ P.support) : J.Reachable (q.getVert a) x := by
    obtain ⟨y, hy⟩ := hx
    apply bandEdges_reachable p q hp hq hLen hadj hab hb hsub ?_ heven x y (hE ▸ (show _ ∈ P.edgeSet from hy))
    intro x y h hne
    rcases hcover (show s(x,y) ∈ J.edgeSet from h) with he | he | he
    · exact he
    · exact (hne ((hi.1 x ⟨y, he⟩).2.2.trans (hi.1 y ⟨x, (show I.Adj x y from he).symm⟩).2.2.symm)).elim
    · exact (hne ((ho.1 x ⟨y, he⟩).2.2.trans (ho.1 y ⟨x, (show O.Adj x y from he).symm⟩).2.2.symm)).elim
  obtain ⟨c', hc', he'⟩ := band_boundary_is_cycle hsubP hcoverP hdis heven hdeg hqAdj hreach hi.2.2 ho.2.2
  have hlen : J.edgeSet.ncard ≤ (bandEdges p q a b).ncard + (I.edgeSet ∪ O.edgeSet).ncard :=
    (Set.ncard_le_ncard hcover).trans (Set.ncard_union_le _ _)
  have hlen' := Set.ncard_union_le I.edgeSet O.edgeSet
  have hband := bandEdges_card_le p q a b
  have hcLen := hc'.isTrail.ncard_edgeSet
  rw [he'] at hcLen
  refine ⟨q.getVert a, c'.mapLe (boundary_le_primal M _), hc'.mapLe _, by simpa using he', ?_⟩
  rw [Walk.length_mapLe]
  change c'.length ≤ I.edgeSet.ncard + O.edgeSet.ncard + 2*(b-a)+1
  calc
    c'.length = J.edgeSet.ncard := hcLen.symm
    _ ≤ (bandEdges p q a b).ncard + (I.edgeSet ∪ O.edgeSet).ncard := hlen
    _ ≤ I.edgeSet.ncard + O.edgeSet.ncard + 2*(b-a)+1 := by omega

end Map

end

end FiveMinus.Miller
