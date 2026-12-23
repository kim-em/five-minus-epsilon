module

public import FiveMinus.MillerLadder
public import FiveMinus.MillerLayers

@[expose] public section

/-! The two short level boundaries that enclose a heavy band. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap
open scoped BigOperators Classical

noncomputable section

variable {D : Type*} [Fintype D] (M : RotationSystem D)
  (hm : SimplePrimal M) (htri : ∀ f, M.perimeter f ≤ 3) (r : M.Vertex) (d : D)

/-- The filled levels use a distinguished dart on an outer face. At distance
zero the region is empty, and at the distance of the dart it is the whole map. -/
def levelFaces (i : ℕ) : Set M.Face :=
  if h : 0 < i ∧ i < (primal M).dist (M.tail d) r then
    filledLevel M r (f := M.face d) (fun hf =>
      (not_lt_of_ge (dist_le_of_near_face M hm htri r hf)) h.2)
  else if i = 0 then ∅ else Set.univ

@[simp] theorem levelFaces_zero : levelFaces M hm htri r d 0 = ∅ := by simp [levelFaces]

theorem levelFaces_full (h : 0 < (primal M).dist (M.tail d) r) :
    levelFaces M hm htri r d ((primal M).dist (M.tail d) r) = Set.univ := by
  simp [levelFaces, h.ne']

theorem levelFaces_inner {i : ℕ} (hi : 0 < i ∧ i < (primal M).dist (M.tail d) r) :
    levelFaces M hm htri r d i = filledLevel M r (f := M.face d) (fun hf =>
      (not_lt_of_ge (dist_le_of_near_face M hm htri r hf)) hi.2) := by simp [levelFaces, hi]

/-- Both incident faces of an edge with a nearer endpoint are in the layer. -/
theorem edge_faces_in_level {i : ℕ} {e : D} (he : (primal M).dist (M.tail e) r < i) :
    M.face e ∈ levelFaces M hm htri r d i ∧ M.face (M.rev e) ∈ levelFaces M hm htri r d i := by
  by_cases hi : i < (primal M).dist (M.tail d) r
  · rw [levelFaces_inner M hm htri r d ⟨Nat.zero_lt_of_lt he, hi⟩]
    refine ⟨fun h => ComponentCompl.notMem_of_mem h ⟨e, rfl, he⟩, fun h => ?_⟩
    exact ComponentCompl.notMem_of_mem h ⟨M.rot e, face_rot M e, by simpa using he⟩
  · simp [levelFaces, hi, (Nat.zero_lt_of_lt he).ne']

/-- Both incident faces of an edge are outside the layer if one endpoint
has a walk to the outer dart staying at distance strictly above the layer. -/
theorem edge_faces_outside_level {i : ℕ} {e : D}
    (p : (primal M).Walk (M.head e) (M.tail d))
    (hp : ∀ x ∈ p.support, i < (primal M).dist x r) :
    M.face e ∉ levelFaces M hm htri r d i ∧ M.face (M.rev e) ∉ levelFaces M hm htri r d i := by
  by_cases hi : i = 0
  · simp [hi]
  have hh := hp _ p.end_mem_support
  have hf : M.face d ∉ nearFaces M r i := fun h => (dist_le_of_near_face M hm htri r h).not_gt hh
  rw [levelFaces_inner M hm htri r d ⟨Nat.pos_of_ne_zero hi, hh⟩]
  let U := (nearFaces M r i)ᶜ
  have hpU (a : D) (ha : M.tail a ∈ p.support) : M.face a ∈ U :=
    fun h => (dist_le_of_near_face M hm htri r h).not_gt (hp _ ha)
  have hface {a : D} (ha : M.tail a = M.head e) :
      M.face a ∈ (dual M).componentComplMk hf := by
    have hr := reach_faces_along_walk M p hpU ha (rfl : M.tail d = M.tail d)
    exact ⟨hpU a (ha.symm ▸ p.start_mem_support), ConnectedComponent.sound hr⟩
  have hfaces : M.face (M.facePerm e) ∈ (dual M).componentComplMk hf := hface (M.tail_facePerm e)
  rw [M.face_facePerm] at hfaces
  exact ⟨not_not_intro hfaces, not_not_intro (hface rfl)⟩

theorem levelFaces_mono : Monotone (levelFaces M hm htri r d) := by
  intro i j hij
  by_cases h : i = 0
  · subst i; simp
  by_cases hj : j < (primal M).dist (M.tail d) r
  · have hi' : 0 < i ∧ i < (primal M).dist (M.tail d) r := ⟨Nat.pos_of_ne_zero h, hij.trans_lt hj⟩
    have hj' : 0 < j ∧ j < (primal M).dist (M.tail d) r := ⟨hi'.1.trans_le hij, hj⟩
    rw [levelFaces_inner M hm htri r d hi', levelFaces_inner M hm htri r d hj']
    exact filledLevel_mono M r hij _ _
  · have hj0 : j ≠ 0 := (Nat.pos_of_ne_zero h).trans_le hij |>.ne'
    simp [levelFaces, hj, hj0]

/-- The sum of the cardinalities of any consecutive set of vertex levels is
bounded by the total number of vertices. -/
private theorem sum_level_card_le (h : ℕ) :
    (∑ j ∈ range h, Fintype.card {v : M.Vertex // (primal M).dist v r = j}) ≤ Fintype.card M.Vertex := by
  simp_rw [Fintype.card_subtype, card_eq_sum_ones]
  rw [sum_fiberwise_eq_sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, mem_range, Nat.cast_id]
  exact card_le_univ _

private def levelCost (i : ℕ) : ℕ :=
  if 0 < i ∧ i < (primal M).dist (M.tail d) r then
    Fintype.card {v : M.Vertex // (primal M).dist v r = i} else 0

private theorem boundary_ncard_le_levelCost (hs : M.Sphere) (i : ℕ) :
    (boundary M (levelFaces M hm htri r d i)).edgeSet.ncard ≤ levelCost M r d i := by
  by_cases hi : 0 < i ∧ i < (primal M).dist (M.tail d) r
  · have : Nonempty D := ⟨d⟩
    have hf : M.face d ∉ nearFaces M r i := fun hf => (dist_le_of_near_face M hm htri r hf).not_gt hi.2
    rw [levelFaces_inner M hm htri r d hi, levelCost, ite_eq_left hi]
    obtain ⟨v, c, hc, he⟩ := filledLevel_cycle M hm hs r hi.1 hf
    rw [← he, hc.isTrail.ncard_edgeSet]
    exact filledLevel_cycle_length_le M hm htri r hf hc he
  · have hbot : boundary M (levelFaces M hm htri r d i) = ⊥ := by
      ext u v
      by_cases h : i = 0 <;> simp [levelFaces, hi, h, boundary]
    simp [hbot]

/-- Either a short level cycle is balanced, or two short levels enclose an
unbalanced band. Their boundary lengths and two segments crossing the band
fit in the claimed length bound. -/
theorem level_cycle_or_band (hs : M.Sphere) (w : M.Face → ℕ)
    (hw : 1 < ∑ f, w f) (hh : 0 < (primal M).dist (M.tail d) r) :
    let height := (primal M).dist (M.tail d) r
    let count := Fintype.card M.Vertex
    let mass (i : ℕ) := ∑ f ∈ univ.filter (fun f => f ∈ levelFaces M hm htri r d i), w f
    let cost (i : ℕ) := (boundary M (levelFaces M hm htri r d i)).edgeSet.ncard
    (∃ (i : ℕ) (v : M.Vertex) (c : (primal M).Walk v v),
      0 < i ∧ i < height ∧ c.IsCycle ∧ c.edgeSet = (boundary M (levelFaces M hm htri r d i)).edgeSet ∧
      c.length ≤ 4 * (Nat.sqrt (count / 2) + 1) ∧ Balanced (∑ f, w f) (mass i)) ∨
    ∃ a b : ℕ, a < b ∧ b ≤ height ∧ 3 * mass a + 1 < (∑ f, w f) ∧
      2 * (∑ f, w f) + 1 < 3 * mass b ∧ cost a + cost b + 2 * (b - a) + 1 ≤ 4 * (Nat.sqrt (count / 2) + 1) := by
  let height := (primal M).dist (M.tail d) r
  let count := Fintype.card M.Vertex
  let mass (i : ℕ) := ∑ f ∈ univ.filter (fun f => f ∈ levelFaces M hm htri r d i), w f
  let cost (i : ℕ) := (boundary M (levelFaces M hm htri r d i)).edgeSet.ncard
  let total := ∑ f, w f
  let L := levelCost M r d
  let stride := Nat.sqrt (count / 2) + 1
  have hspos : 0 < stride := Nat.succ_pos _
  have hlevels : ∑ i ∈ range height, L i ≤ count := by
    refine (sum_le_sum (fun i _ => ?_)).trans (sum_level_card_le M r height)
    unfold L levelCost
    split <;> simp
  obtain ⟨j, hj, hlight⟩ := exists_light_residue hspos L hlevels
  let levels := (range height).filter (fun i => i % stride = j)
  let K := insert 0 (insert height levels)
  have h0 : mass 0 = 0 := by simp [mass]
  have hN : mass height = total := by simp [mass, height, levelFaces_full M hm htri r d hh, total]
  have hL0 : L 0 = 0 := by simp [L, levelCost]
  have hLN : L height = 0 := by simp [L, levelCost, height]
  have hK : ∑ i ∈ K, L i ≤ count / stride := by
    have hstep {z : ℕ} (J : Finset ℕ) (hz : L z = 0) :
        ∑ i ∈ insert z J, L i = ∑ i ∈ J, L i := by
      by_cases h : z ∈ J
      · rw [insert_eq_of_mem h]
      · rw [sum_insert h, hz, zero_add]
    change ∑ i ∈ insert 0 (insert height levels), L i ≤ count / stride
    rw [hstep _ hL0, hstep _ hLN]
    exact hlight
  have hlen : count / stride + 2 * stride + 1 ≤ 4 * stride := light_residue_length count
  rcases exists_balanced_level_or_band hj hw mass h0 hN with ⟨i, hi, hb⟩ | ⟨a, ha, b, hb, hab, hgap, ha', hb'⟩
  · have hi0 : 0 < i := by
      have := hb.1
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, h0] at this
      omega
    have hih : i < height := by
      simp only [mem_insert, mem_filter, mem_range] at hi
      rcases hi with rfl | rfl | h
      · omega
      · have hb := hb.2
        rw [hN] at hb
        omega
      · exact h.1
    have : Nonempty D := ⟨d⟩
    have hfo : M.face d ∉ nearFaces M r i := fun h => (dist_le_of_near_face M hm htri r h).not_gt hih
    obtain ⟨v, c, hc, he⟩ := filledLevel_cycle M hm hs r hi0 hfo
    have he' : c.edgeSet = (boundary M (levelFaces M hm htri r d i)).edgeSet := by
      rw [levelFaces_inner M hm htri r d ⟨hi0, hih⟩, he]
    have hlenC : c.length ≤ L i := by
      rw [← hc.isTrail.ncard_edgeSet, he']
      exact boundary_ncard_le_levelCost M hm htri r d hs i
    have hsingle := (single_le_sum (f := L) (fun j _ => Nat.zero_le (L j)) hi).trans hK
    exact .inl ⟨i, v, c, hi0, hih, hc, he', show c.length ≤ 4 * stride by omega, hb⟩
  · have hbh : b ≤ height := by
      simp only [mem_insert, mem_filter, mem_range] at hb
      rcases hb with rfl | rfl | h <;> omega
    have hpair : L a + L b ≤ count / stride := by
      rw [← sum_pair (f := L) (ne_of_lt hab)]
      apply le_trans (sum_le_sum_of_subset_of_nonneg (s := {a, b}) (t := K) ?_ (fun _ _ _ => Nat.zero_le _)) hK
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ha
      · rwa [mem_singleton.mp hi]
    have h₁ : cost a ≤ L a := boundary_ncard_le_levelCost M hm htri r d hs a
    have h₂ : cost b ≤ L b := boundary_ncard_le_levelCost M hm htri r d hs b
    exact .inr ⟨a, b, hab, hbh, ha', hb',
      show cost a + cost b + 2 * (b - a) + 1 ≤ 4 * stride by omega⟩

end

end FiveMinus.Miller
