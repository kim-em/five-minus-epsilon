module

public import FiveMinus.ChargesMap

@[expose] public section

/-! Two adjacent unmarked sixes and their links form a double wheel.
Excluding a wheel whose vertices are all unmarked makes the second
distance layer independent and bounds its edges to the first layer. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped Classical

variable {V O F : Type*} [Fintype V] [Fintype O] [Fintype F]
variable {C : DiscCounts V O F}

/-- A chordless cyclic link of six neighbours. -/
structure SixLink (C : DiscCounts V O F) (v : V) where
  link : Fin 6 ≃ InteriorNeighbor C v
  induced : ∀ i j, (link j).val ∈ C.neighbors (link i).val ↔ j = i + 1 ∨ j = i + 5

namespace SixLink

variable {v : V} (L : SixLink C v)

def shift (start : Fin 6) : SixLink C v where
  link := (Equiv.addRight start).trans L.link
  induced := by
    intro i j
    change (L.link (j + start)).val ∈ C.neighbors (L.link (i + start)).val ↔ _
    rw [L.induced]
    have shift_comm (a : Fin 6) : i + start + a = i + a + start := by ac_rfl
    rw [shift_comm 1, shift_comm 5]
    simp

omit [Fintype V] [Fintype O] [Fintype F] in
theorem pair_eq_of_val_eq {i j : Fin 6} (h : (L.link i).val = (L.link j).val) : i = j :=
  L.link.injective (Subtype.ext h)

omit [Fintype V] [Fintype O] [Fintype F] in
theorem common_neighbors {w : V} (h : (L.link 0).val = w) :
    C.neighbors v ∩ C.neighbors w = {(L.link 1).val, (L.link 5).val} := by
  ext u
  constructor
  · intro hu
    obtain ⟨hv, hw⟩ := Finset.mem_inter.mp hu
    obtain ⟨i, hi⟩ := L.link.surjective ⟨u, hv⟩
    have he : (L.link i).val = u := congrArg Subtype.val hi
    rw [← h, ← he, L.induced] at hw
    rcases hw with hi | hi
    · exact Finset.mem_insert.mpr (Or.inl (by simpa [hi] using he.symm))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by simpa [hi] using he.symm)))
  · intro hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(L.link 1).property, h ▸ (L.induced 0 1).mpr (Or.inl rfl)⟩
    · exact Finset.mem_inter.mpr ⟨(L.link 5).property, h ▸ (L.induced 0 5).mpr (Or.inr rfl)⟩

end SixLink

/-- A chordless quadrilateral containing an unmarked vertex is excluded by
the facial short-cycle restriction. -/
def NoUnmarkedQuadrilateral (C : DiscCounts V O F) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    b ∈ C.neighbors a → c ∈ C.neighbors b → d ∈ C.neighbors c → a ∈ C.neighbors d →
    c ∉ C.neighbors a → d ∉ C.neighbors b → a ∈ C.marked

/-- The closed neighbourhoods of two adjacent sixes. Each individual link
is induced. Their intersection is the two ends and the two common tips,
and the two exclusive parts have no edges between them. -/
structure DoubleWheel (C : DiscCounts V O F) where
  a : V
  b : V
  left : SixLink C a
  right : SixLink C b
  leftCenter : (left.link 0).val = b
  rightCenter : (right.link 0).val = a
  noCross : ∀ x ∈ C.neighbors a, ∀ y ∈ C.neighbors b, x ≠ b → y ≠ a →
    x ∉ C.neighbors b → y ∉ C.neighbors a → y ∉ C.neighbors x

namespace DoubleWheel

variable (W : DoubleWheel C)

def vertices : Finset V := (insert W.a (C.neighbors W.a)) ∪ (insert W.b (C.neighbors W.b))

omit [Fintype V] [Fintype O] [Fintype F] in
theorem adj (W : DoubleWheel C) : W.b ∈ C.neighbors W.a :=
  W.leftCenter ▸ (W.left.link 0).property

omit [Fintype V] [Fintype O] [Fintype F] in
theorem unique_tips :
    C.neighbors W.a ∩ C.neighbors W.b = {(W.left.link 1).val, (W.left.link 5).val} :=
  W.left.common_neighbors W.leftCenter

omit [Fintype V] [Fintype O] [Fintype F] in
theorem card (G : InteriorGraph C) : W.vertices.card = 10 := by
  have hab : W.a ≠ W.b := fun h => G.loopless W.a (by simpa only [h] using W.adj)
  have ha : (C.neighbors W.a).card = 6 :=
    (Fintype.card_coe _).symm.trans ((Fintype.card_congr W.left.link).symm.trans (Fintype.card_fin 6))
  have hb : (C.neighbors W.b).card = 6 :=
    (Fintype.card_coe _).symm.trans ((Fintype.card_congr W.right.link).symm.trans (Fintype.card_fin 6))
  have hinter : (insert W.a (C.neighbors W.a)) ∩ (insert W.b (C.neighbors W.b)) =
      insert W.a (insert W.b (C.neighbors W.a ∩ C.neighbors W.b)) := by
    ext v
    have hab' := G.symmetric _ _ W.adj
    simp only [Finset.mem_inter, Finset.mem_insert]
    by_cases hv : v = W.a
    · simp [hv, hab']
    by_cases hv' : v = W.b
    · simp [hv', W.adj]
    · simp [hv, hv']
  have htip : (C.neighbors W.a ∩ C.neighbors W.b).card = 2 := by
    rw [W.unique_tips, Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton]
    exact fun h => (by decide : (1 : Fin 6) ≠ 5) (W.left.pair_eq_of_val_eq h)
  have hcard := Finset.card_union_add_card_inter (insert W.a (C.neighbors W.a))
    (insert W.b (C.neighbors W.b))
  rw [hinter, Finset.card_insert_of_notMem (G.loopless W.a),
    Finset.card_insert_of_notMem (G.loopless W.b), ha, hb,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, htip] at hcard
  · exact Nat.add_right_cancel (hcard.trans (by decide : 6 + 1 + (6 + 1) = 10 + (2 + 1 + 1)))
  · simp [G.loopless W.b]
  · simp [hab, G.loopless W.a]

end DoubleWheel

/-- Every vertex outside the marks has degree six and no rim contacts. -/
theorem flat_counts (minimum : ∀ v, 5 ≤ C.degree v) {v : V} (hv : v ∉ C.marked) :
    C.degree v = 6 ∧ C.contact v = 0 := by
  have hf : v ∉ C.fives := fun h => hv (by simp [DiscCounts.marked, h])
  have hh : v ∉ C.high := fun h => hv (by simp [DiscCounts.marked, h])
  have he : v ∉ C.exposed := fun h => hv (by simp [DiscCounts.marked, h])
  simp [DiscCounts.fives] at hf
  simp [DiscCounts.high] at hh
  simp [DiscCounts.exposed] at he
  have := minimum v
  omega

/-- Two adjacent vertices with induced six-links form a double wheel once
chordless quadrilaterals through the first vertex are excluded. -/
theorem doubleWheel_of_adjacent (G : InteriorGraph C) (noFour : NoUnmarkedQuadrilateral C)
    {a b : V} (hab : b ∈ C.neighbors a) (unmarkedA : a ∉ C.marked)
    (left : SixLink C a) (right : SixLink C b) :
    ∃ W : DoubleWheel C, W.a = a ∧ W.b = b := by
  let A := left
  let B := right
  obtain ⟨ai, hai⟩ := A.link.surjective ⟨b, hab⟩
  obtain ⟨bi, hbi⟩ := B.link.surjective ⟨a, G.symmetric _ _ hab⟩
  let W : DoubleWheel C := {
    a := a
    b := b
    left := A.shift ai
    right := B.shift bi
    leftCenter := by simpa [SixLink.shift] using congrArg Subtype.val hai
    rightCenter := by simpa [SixLink.shift] using congrArg Subtype.val hbi
    noCross := by
      intro x hax y hby hxb hya hnx hny hxy
      apply unmarkedA
      have hab' : a ≠ b := fun h => G.loopless a (h.symm ▸ hab)
      have hay : a ≠ y := hya.symm
      have hax' : a ≠ x := fun h => G.loopless a (h.symm ▸ hax)
      have hby' : b ≠ y := fun h => G.loopless b (h.symm ▸ hby)
      have hyx : y ≠ x := fun h => hny (h.symm ▸ hax)
      exact noFour a b y x hab' hay hax' hby' hxb.symm hyx hab hby
        (G.symmetric _ _ hxy) (G.symmetric _ _ hax) hny hnx }
  exact ⟨W, rfl, rfl⟩

/-- If a vertex is not within two steps of the marks, the two closed
neighbourhoods around each incident edge contain only unmarked vertices. -/
theorem radius_of_no_doubleWheel (G : InteriorGraph C) (minimum : ∀ v, 5 ≤ C.degree v)
    (inducedLink : ∀ v, v ∉ C.marked → SixLink C v)
    (noFour : NoUnmarkedQuadrilateral C)
    (exclude : ∀ W : DoubleWheel C, (∀ v ∈ W.vertices, v ∉ C.marked) → False) :
    (Finset.univ : Finset V) ⊆
      (C.marked ∪ (C.marked.biUnion C.neighbors \ C.marked)) ∪
        (C.marked.biUnion C.neighbors \ C.marked).biUnion C.neighbors := by
  intro a _
  by_contra ha
  let fringe := C.marked.biUnion C.neighbors \ C.marked
  change a ∉ (C.marked ∪ fringe) ∪ fringe.biUnion C.neighbors at ha
  have unmarkedA : a ∉ C.marked := fun h =>
    ha (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have nearA : ∀ v ∈ C.neighbors a, v ∉ C.marked := by
    intro v hAdj hv
    have hra : a ∈ fringe := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨v, hv, G.symmetric _ _ hAdj⟩, unmarkedA⟩
    exact ha (Finset.mem_union_left _ (Finset.mem_union_right _ hra))
  have hcard : (C.neighbors a).card = 6 := by
    obtain ⟨hd, hc⟩ := flat_counts minimum unmarkedA
    have := G.degreeEq a
    omega
  obtain ⟨b, hab⟩ := Finset.card_pos.mp (by omega : 0 < (C.neighbors a).card)
  have unmarkedB := nearA b hab
  have nearB : ∀ v ∈ C.neighbors b, v ∉ C.marked := by
    intro v hbv hv
    have hnb : b ∈ fringe := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨v, hv, G.symmetric _ _ hbv⟩, unmarkedB⟩
    exact ha (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hnb, G.symmetric _ _ hab⟩))
  obtain ⟨W, hWa, hWb⟩ := doubleWheel_of_adjacent G noFour hab unmarkedA
    (inducedLink a unmarkedA) (inducedLink b unmarkedB)
  apply exclude W
  intro v hv
  simp only [DoubleWheel.vertices, hWa, hWb] at hv
  simp only [Finset.mem_union, Finset.mem_insert] at hv
  rcases hv with (rfl | hv) | (rfl | hv)
  · exact unmarkedA
  · exact nearA v hv
  · exact unmarkedB
  · exact nearB v hv

namespace DiscCounts

/-- The unmarked vertices adjacent to a mark. -/
def firstLayer (C : DiscCounts V O F) : Finset V :=
  C.marked.biUnion C.neighbors \ C.marked

/-- The unmarked vertices whose neighbours are also unmarked. -/
def secondLayer (C : DiscCounts V O F) : Finset V :=
  Finset.univ \ (C.marked ∪ C.firstLayer)

theorem mem_secondLayer (G : InteriorGraph C) {v : V} :
    v ∈ C.secondLayer ↔ v ∉ C.marked ∧ ∀ w ∈ C.neighbors v, w ∉ C.marked := by
  simp only [secondLayer, mem_sdiff, mem_univ, mem_union, firstLayer, mem_biUnion,
    true_and, not_or]
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨hu, fun w hw hm => h ⟨⟨w, hm, G.symmetric _ _ hw⟩, hu⟩⟩
  · rintro ⟨hu, h⟩
    exact ⟨hu, fun ⟨⟨w, hm, hw⟩, _⟩ => h w (G.symmetric _ _ hw) hm⟩

theorem secondLayer_independent (G : InteriorGraph C)
    (links : ∀ v, v ∉ C.marked → SixLink C v) (noFour : NoUnmarkedQuadrilateral C)
    (exclude : ∀ W : DoubleWheel C, (∀ v ∈ W.vertices, v ∉ C.marked) → False) :
    ∀ a ∈ C.secondLayer, ∀ b ∈ C.secondLayer, b ∉ C.neighbors a := by
  intro a ha b hb hab
  obtain ⟨hua, hna⟩ := (C.mem_secondLayer G).mp ha
  obtain ⟨hub, hnb⟩ := (C.mem_secondLayer G).mp hb
  obtain ⟨W, hWa, hWb⟩ := doubleWheel_of_adjacent G noFour hab hua (links a hua) (links b hub)
  apply exclude W
  intro v hv
  simp only [DoubleWheel.vertices, hWa, hWb, mem_union, mem_insert] at hv
  rcases hv with (rfl | hv) | (rfl | hv)
  · exact hua
  · exact hna v hv
  · exact hub
  · exact hnb v hv

/-- A marked neighbour rules out three positions of the six-link. Among
the remaining positions, two consecutive ones cannot both lie in the
independent second layer. -/
theorem secondLayer_at_first (G : InteriorGraph C)
    (links : ∀ v, v ∉ C.marked → SixLink C v)
    (indep : ∀ a ∈ C.secondLayer, ∀ b ∈ C.secondLayer, b ∉ C.neighbors a)
    {v : V} (hv : v ∈ C.firstLayer) :
    (C.neighbors v ∩ C.secondLayer).card ≤ 2 := by
  obtain ⟨⟨w, hw, hAdj⟩, hu⟩ := mem_sdiff.mp hv |>.imp_left mem_biUnion.mp
  let L := links v hu
  obtain ⟨i, hi⟩ := L.link.surjective ⟨w, G.symmetric _ _ hAdj⟩
  let A := L.shift i
  have h0 : (A.link 0).val = w := by
    simpa [A, SixLink.shift] using congrArg Subtype.val hi
  have hmark : (A.link 0).val ∈ C.marked := h0 ▸ hw
  have h03 : (A.link 0).val ∉ C.secondLayer := fun h => ((C.mem_secondLayer G).mp h).1 hmark
  have hf (j : Fin 6) (hj : j = 1 ∨ j = 5) : (A.link j).val ∉ C.secondLayer := by
    intro h
    exact ((C.mem_secondLayer G).mp h).2 _ (G.symmetric _ _ ((A.induced 0 j).mpr (by simpa using hj))) hmark
  have hsubset (j : Fin 6) (hj : (A.link j).val ∈ C.secondLayer) : j = 2 ∨ j = 3 ∨ j = 4 := by
    fin_cases j
    · exact (h03 hj).elim
    · exact (hf 1 (Or.inl rfl) hj).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (hf 5 (Or.inr rfl) hj).elim
  have hpair (a b : V) (cover : ∀ j : Fin 6, (A.link j).val ∈ C.secondLayer →
      (A.link j).val = a ∨ (A.link j).val = b) :
      (C.neighbors v ∩ C.secondLayer).card ≤ 2 := by
    have hsub : C.neighbors v ∩ C.secondLayer ⊆ {a, b} := by
      intro x hx
      obtain ⟨j, hj⟩ := A.link.surjective ⟨x, (mem_inter.mp hx).1⟩
      have he : (A.link j).val = x := congrArg Subtype.val hj
      simpa only [he, mem_insert, mem_singleton] using cover j (he.symm ▸ (mem_inter.mp hx).2)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  by_cases h2 : (A.link 2).val ∈ C.secondLayer
  · have h3 : (A.link 3).val ∉ C.secondLayer := fun h =>
      indep _ h2 _ h ((A.induced 2 3).mpr (Or.inl rfl))
    refine hpair (A.link 2).val (A.link 4).val ?_
    intro j hj
    rcases hsubset j hj with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (h3 hj).elim
    · exact Or.inr rfl
  · refine hpair (A.link 3).val (A.link 4).val ?_
    intro j hj
    rcases hsubset j hj with rfl | rfl | rfl
    · exact (h2 hj).elim
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Count the edges between the two layers at their two ends. -/
theorem layer_edge_count (G : InteriorGraph C)
    (links : ∀ v, v ∉ C.marked → SixLink C v)
    (noFour : NoUnmarkedQuadrilateral C)
    (exclude : ∀ W : DoubleWheel C, (∀ v ∈ W.vertices, v ∉ C.marked) → False) :
    6 * C.secondLayer.card ≤ 2 * C.firstLayer.card := by
  have indep := C.secondLayer_independent G links noFour exclude
  have hfirst (v : V) (hv : v ∈ C.secondLayer) : C.neighbors v ⊆ C.firstLayer := by
    intro w hw
    have hu := ((C.mem_secondLayer G).mp hv).2 w hw
    by_contra hn
    exact indep v hv w (by simp [secondLayer, hu, hn]) hw
  have hcard (v : V) (hv : v ∈ C.secondLayer) : (C.neighbors v).card = 6 :=
    (Fintype.card_coe _).symm.trans
      ((Fintype.card_congr (links v ((C.mem_secondLayer G).mp hv).1).link).symm.trans
        (Fintype.card_fin 6))
  calc
    6 * C.secondLayer.card = ∑ v ∈ C.secondLayer, (C.neighbors v).card := by
      rw [Finset.sum_congr rfl hcard]
      simp [mul_comm]
    _ = ∑ v ∈ C.secondLayer, ∑ w ∈ C.firstLayer, if w ∈ C.neighbors v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp only [mem_filter]
      exact ⟨fun h => ⟨hfirst v hv h, h⟩, And.right⟩
    _ = ∑ w ∈ C.firstLayer, (C.neighbors w ∩ C.secondLayer).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [mem_filter, mem_inter]
      exact ⟨fun ⟨h, e⟩ => ⟨G.symmetric _ _ e, h⟩,
        fun ⟨e, h⟩ => ⟨h, G.symmetric _ _ e⟩⟩
    _ ≤ ∑ _ ∈ C.firstLayer, 2 := Finset.sum_le_sum fun _ hv =>
      C.secondLayer_at_first G links indep hv
    _ = 2 * C.firstLayer.card := by simp [mul_comm]

theorem area_of_flat_layers (G : InteriorGraph C) (minimum : ∀ v, 5 ≤ C.degree v)
    (links : ∀ v, v ∉ C.marked → SixLink C v)
    (noFour : NoUnmarkedQuadrilateral C)
    (exclude : ∀ W : DoubleWheel C, (∀ v ∈ W.vertices, v ∉ C.marked) → False)
    (exposedOuter : C.exposed ⊆ C.outer) :
    (Fintype.card V : ℝ) ≤ 9 * C.marked.card + 4/3 * (C.X - C.deepFives.card) := by
  have hlayers := C.layer_edge_count G links noFour exclude
  have hdegree := sum_degrees C.marked C.degree (fun v _ => minimum v)
  have hfives : C.marked.filter (fun v => C.degree v = 5) = C.fives := by
    ext v
    simp only [mem_filter, DiscCounts.fives, mem_univ, true_and]
    exact and_iff_right_of_imp fun hv => by simp [DiscCounts.marked, DiscCounts.fives, hv]
  rw [hfives] at hdegree
  have hsurplus : (∑ v ∈ C.marked, surplus (C.degree v)) ≤ C.excess :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdeep : C.deepFives.card ≤ C.fives.card :=
    Finset.card_le_card (Finset.filter_subset _ C.fives)
  have hfirst : C.firstLayer.card ≤ ∑ v ∈ C.marked, C.degree v :=
    (Finset.card_le_card Finset.sdiff_subset).trans <|
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => by have := G.degreeEq v; omega)
  have htotal : Fintype.card V = C.marked.card + C.firstLayer.card + C.secondLayer.card := by
    have hd : Disjoint C.marked C.firstLayer := disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hd]
    have hs := Finset.card_sdiff_of_subset
      (Finset.subset_univ (C.marked ∪ C.firstLayer))
    rw [Finset.card_univ] at hs
    change C.secondLayer.card = _ at hs
    have hu : (C.marked ∪ C.firstLayer).card ≤ Fintype.card V := by
      simpa using Finset.card_le_card (Finset.subset_univ (C.marked ∪ C.firstLayer))
    omega
  have hunexposed : C.exposed.card ≤ Fintype.card O :=
    (Finset.card_le_card exposedOuter).trans
      (Finset.card_image_le.trans_eq Finset.card_univ)
  have hnat : 3 * Fintype.card V + 4 * C.deepFives.card ≤ 27 * C.marked.card + 4 * C.excess := by
    omega
  have hreal : 3 * (Fintype.card V : ℝ) + 4 * C.deepFives.card ≤
      27 * C.marked.card + 4 * C.excess := by exact_mod_cast hnat
  have hexposed : (C.exposed.card : ℝ) ≤ Fintype.card O := by exact_mod_cast hunexposed
  have hx : (C.excess : ℝ) ≤ C.X := by
    unfold X
    have hd : 0 ≤ (C.delta : ℝ) := by positivity
    have hh : 0 ≤ ((C.exposed \ C.fives).card : ℝ) := by positivity
    have hn : 0 ≤ (C.longFaces : ℝ) := by positivity
    linarith
  linarith

end DiscCounts

end FiveMinus.Discharge
