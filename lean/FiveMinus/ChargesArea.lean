module

public import FiveMinus.ChargesEmbedding

@[expose] public section

/-! Payments in units of one hundredth and the corresponding area estimate. -/

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped BigOperators Classical

variable {V O F : Type*} [Fintype V] [Fintype O] [Fintype F]
variable {C : DiscCounts V O F}

namespace PayerAllocation

omit [Fintype O] [Fintype F] in
/-- Each exceptional payment uses both exposed flank positions. These
positions are disjoint from the positions used for ordinary payments. -/
theorem weighted_slots (P : PayerAllocation C) (G : InteriorGraph C) (v : V)
    (exposed : 0 < C.contact v) :
    (∑ w ∈ C.deepFives, (P.pay .noGap v w + P.pay .oneGap v w)) +
      2 * (∑ w ∈ C.deepFives, P.pay .exceptional v w) ≤ C.degree v - 1 := by
  let slots := (P.exceptionalRecipients v).biUnion (fun w => P.flanks w v)
  have hdisj : (P.exceptionalRecipients v : Set V).PairwiseDisjoint (fun w => P.flanks w v) := by
    intro w hw w' hw' hne
    obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw', hp'⟩ := Finset.mem_filter.mp hw'
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    exact hne (P.flankOwner v w hw hp a ha w' hw' (P.flankRecipient v w' hw' hp' a ha'))
  have hslot : slots.card = 2 * (P.exceptionalRecipients v).card := by
    rw [Finset.card_biUnion hdisj]
    calc
      _ = ∑ _ ∈ P.exceptionalRecipients v, 2 := Finset.sum_congr rfl (fun w hw => by
        obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
        exact P.twoFlanks v w hw hp)
      _ = _ := by simp [mul_comm]
  have hd : Disjoint (P.recipients v) slots := by
    apply Finset.disjoint_left.mpr
    intro a ha hs
    obtain ⟨w, hw, hflank⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
    have := P.flankExposed v w hw hp a hflank
    have := (mem_deepFives_iff.mp (Finset.mem_filter.mp ha).1).2
    omega
  have hsub : P.recipients v ∪ slots ⊆ C.neighbors v := by
    intro a ha
    rcases Finset.mem_union.mp ha with hr | hs
    · exact P.recipients_subset_neighbors v hr
    · obtain ⟨w, hw, ha⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
      exact P.flankAdjacent v w hw hp ha
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hslot, ← P.exceptional_count] at hc
  have ho := P.ordinary_count_le v
  have hdegree := G.degreeEq v
  omega

end PayerAllocation

namespace SectorIncidence

/-- The number of bounded nontriangular face corners at vertices other than
deep fives. A vertex is counted once for each occurrence. -/
def otherCorners (S : SectorIncidence C) : ℕ :=
  ∑ f, (Finset.univ.filter fun j => S.boundary f j ∉ C.deepFives).card

end SectorIncidence

theorem face_payment {length gaps other : ℕ} (hl : 4 ≤ length)
    (hg : gaps + other ≤ length) (hfour : length = 4 → gaps ≤ 3) :
    56 * (gaps : ℝ) ≤ 100 * ((length : ℝ) - 3 + 0.8) -
      56 * max 0 ((other : ℝ) - 1) := by
  have hgo : (gaps : ℝ) + other ≤ length := by exact_mod_cast hg
  by_cases hn : (other : ℝ) - 1 ≤ 0
  · rw [max_eq_left hn, mul_zero, sub_zero]
    by_cases h : length = 4
    · have hs : (gaps : ℝ) ≤ 3 := by exact_mod_cast hfour h
      subst length
      norm_num
      linarith
    · have hs : (5 : ℝ) ≤ length := by exact_mod_cast (show 5 ≤ length by omega)
      have ho : (0 : ℝ) ≤ other := Nat.cast_nonneg _
      linarith
  · rw [max_eq_right (by linarith : 0 ≤ (other : ℝ) - 1)]
    have hs : (4 : ℝ) ≤ length := by exact_mod_cast hl
    linarith

theorem vertex_payment {degree ordinary exceptional : ℕ} {exposed : Bool}
    (noLow : degree ≤ 6 → ordinary + exceptional = 0)
    (total : ordinary ≤ degree)
    (weighted : exposed = true → ordinary + 2 * exceptional ≤ degree - 1)
    (noExceptional : exposed = false → exceptional = 0)
    (seven : exposed = false → degree = 7 → ordinary ≤ 4) :
    25 * (ordinary : ℝ) + 50 * (exceptional : ℝ) ≤
      100 * (surplus degree : ℝ) + (if exposed then 50 else 0) := by
  by_cases hlow : degree ≤ 6
  · have ho : ordinary = 0 := by have := noLow hlow; omega
    have he : exceptional = 0 := by have := noLow hlow; omega
    cases exposed <;> simp [ho, he, surplus, Nat.sub_eq_zero_of_le hlow]
  have hs : (surplus degree : ℝ) = (degree : ℝ) - 6 := by
    unfold surplus
    exact_mod_cast Nat.cast_sub (show 6 ≤ degree by omega) (R := ℝ)
  rw [hs]
  cases exposed
  · have he := noExceptional rfl
    simp only [Bool.false_eq_true, ↓reduceIte, he, Nat.cast_zero, mul_zero, add_zero]
    by_cases h : degree = 7
    · have ho : (ordinary : ℝ) ≤ 4 := by exact_mod_cast seven rfl h
      subst degree
      norm_num
      linarith
    · have hd : (8 : ℝ) ≤ degree := by exact_mod_cast (show 8 ≤ degree by omega)
      have ho : (ordinary : ℝ) ≤ degree := by exact_mod_cast total
      linarith
  · simp only [↓reduceIte]
    have ht : ordinary + 2 * exceptional + 1 ≤ degree := by have := weighted rfl; omega
    have ht' : (ordinary : ℝ) + 2 * exceptional + 1 ≤ degree := by exact_mod_cast ht
    have hd : (7 : ℝ) ≤ degree := by exact_mod_cast (show 7 ≤ degree by omega)
    linarith

/-- Use 106 units for a deep five, saving units on unused visits, unused
face corners and contacts at other degrees. -/
theorem LinkEmbedding.charge320 {S : SectorIncidence C} {G : InteriorGraph C}
    (E : LinkEmbedding C S G) (rules : E.SplitRules)
    (minimum : ∀ v, 5 ≤ C.degree v) (exposedOuter : C.exposed ⊆ C.outer)
    (minLength : ∀ f, 4 ≤ C.length f) (boundedFaces : Fintype.card F ≤ C.longFaces) :
    106 * (C.deepFives.card : ℝ) ≤ 100 * C.X -
      44 * ((Fintype.card O : ℝ) - C.exposed.card) - 50 * (C.exposed \ C.fives).card -
      56 * max 0 ((S.otherCorners : ℝ) - C.longFaces) := by
  let L := E.deepLinks rules
  let P := L.allocation G minimum
  let Q := L.localCharges G minimum
  let bv (f : F) := (Finset.univ.filter fun j => S.boundary f j ∉ C.deepFives).card
  let vpay (v w : V) : ℝ := 25 * Q.noGap v w + 25 * Q.oneGap v w + 50 * Q.exceptional v w
  have hget : 106 * (C.deepFives.card : ℝ) ≤
      56 * (∑ w ∈ C.deepFives, (Q.outerGaps w : ℝ)) +
      (∑ f, 56 * ∑ w ∈ C.deepFives, (Q.boundedGaps f w : ℝ)) +
      ∑ v, ∑ w ∈ C.deepFives, vpay v w := by
    calc
      _ = ∑ _ ∈ C.deepFives, (106 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ w ∈ C.deepFives, (56 * (Q.outerGaps w + ∑ f, (Q.boundedGaps f w : ℝ)) +
          ∑ v, vpay v w) := by
        apply Finset.sum_le_sum
        intro w hw
        have hz : (0 : ℝ) ≤ ∑ v, (Q.noGap v w : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have ho : (0 : ℝ) ≤ ∑ v, (Q.oneGap v w : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have he : (0 : ℝ) ≤ ∑ v, (Q.exceptional v w : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        simp only [vpay, Finset.sum_add_distrib, ← Finset.mul_sum]
        let gaps : ℝ := Q.outerGaps w + ∑ f, (Q.boundedGaps f w : ℝ)
        change 106 ≤ 56 * gaps + _
        rcases Q.recipient w hw with h | ⟨hg, h⟩ | ⟨hg, h⟩ | ⟨hg, h⟩
        · have hg' : 2 ≤ gaps := by dsimp [gaps]; exact_mod_cast h
          linarith
        · have hg' : gaps = 0 := by dsimp [gaps]; exact_mod_cast hg
          have h' : (5 : ℝ) ≤ ∑ v, (Q.noGap v w : ℝ) := by exact_mod_cast h
          linarith
        · have hg' : gaps = 1 := by dsimp [gaps]; exact_mod_cast hg
          have h' : (2 : ℝ) ≤ ∑ v, (Q.oneGap v w : ℝ) := by exact_mod_cast h
          linarith
        · have hg' : gaps = 1 := by dsimp [gaps]; exact_mod_cast hg
          have h' : (1 : ℝ) ≤ ∑ v, (Q.exceptional v w : ℝ) := by exact_mod_cast h
          linarith
      _ = _ := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun w f => 56 * (Q.boundedGaps f w : ℝ)),
          Finset.sum_comm (f := fun w v => vpay v w)]
  have hB := (Finset.card_le_card exposedOuter).trans
    ((Finset.card_image_le (s := Finset.univ)).trans_eq Finset.card_univ)
  have ho : 56 * (∑ w ∈ C.deepFives, (Q.outerGaps w : ℝ)) ≤
      56 * ((Fintype.card O : ℝ) - C.exposed.card) := by
    have h := Q.outerSlots.trans (unexposed_visits_le C.visit C.exposed exposedOuter)
    have h' : (∑ w ∈ C.deepFives, (Q.outerGaps w : ℝ)) ≤
        ((Fintype.card O - C.exposed.card : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hB] at h'
    linarith
  have hlength : ∑ f, ((C.length f : ℝ) - 3) = (C.delta : ℝ) := by
    unfold DiscCounts.delta
    push_cast only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Nat.cast_sub ((by decide : 3 ≤ 4).trans (minLength f))]
    norm_num
  have hf : ∑ f, 56 * ∑ w ∈ C.deepFives, (Q.boundedGaps f w : ℝ) ≤
      100 * ((C.delta : ℝ) + 0.8 * C.longFaces) -
        56 * max 0 ((S.otherCorners : ℝ) - C.longFaces) := by
    have hper (f : F) : 56 * ∑ w ∈ C.deepFives, (Q.boundedGaps f w : ℝ) ≤
        100 * ((C.length f : ℝ) - 3 + 0.8) - 56 * max 0 ((bv f : ℝ) - 1) := by
      have hg := (S.reindex S.shift).bounded_slots f
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (C.length f)))) (fun j => S.boundary f j ∈ C.deepFives)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      have hslot : (∑ w ∈ C.deepFives, Q.boundedGaps f w) + bv f ≤ C.length f := by
        change (∑ w ∈ C.deepFives, ((S.reindex S.shift).facePositions f w).card) + bv f ≤ C.length f
        change (∑ w ∈ C.deepFives, ((S.reindex S.shift).facePositions f w).card) ≤ _ at hg
        exact (Nat.add_le_add_right hg _).trans_eq hpart
      simpa only [Nat.cast_sum] using face_payment (minLength f) hslot (Q.fourCorners f)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset F)) fun f _ => hper f
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, hlength, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
    have hnonneg : 0 ≤ ∑ f, max (0 : ℝ) ((bv f : ℝ) - 1) :=
      Finset.sum_nonneg fun f _ => le_max_left _ _
    have hmax : ∑ f, ((bv f : ℝ) - 1) ≤ ∑ f, max 0 ((bv f : ℝ) - 1) :=
      Finset.sum_le_sum fun _ _ => le_max_right _ _
    have hcount : (∑ f, (bv f : ℝ)) = S.otherCorners := by simp [bv, SectorIncidence.otherCorners]
    simp only [Finset.sum_sub_distrib, hcount, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ] at hmax
    have hfaces : (Fintype.card F : ℝ) ≤ C.longFaces := by exact_mod_cast boundedFaces
    rw [← Finset.mul_sum] at h
    rw [← Finset.mul_sum]
    by_cases hn : (S.otherCorners : ℝ) - C.longFaces ≤ 0
    · rw [max_eq_left hn]
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ (S.otherCorners : ℝ) - C.longFaces)]
      linarith
  have hv : ∑ v, ∑ w ∈ C.deepFives, vpay v w ≤
      100 * (C.excess : ℝ) + 50 * (C.exposed \ C.fives).card := by
    have hper (v : V) : ∑ w ∈ C.deepFives, vpay v w ≤
        100 * (surplus (C.degree v) : ℝ) + (if v ∈ C.exposed \ C.fives then 50 else 0) := by
      let o := ∑ w ∈ C.deepFives, (Q.noGap v w + Q.oneGap v w)
      let e := ∑ w ∈ C.deepFives, Q.exceptional v w
      have hsum : o + e = ∑ w ∈ C.deepFives, (Q.noGap v w + Q.oneGap v w + Q.exceptional v w) :=
        (Finset.sum_add_distrib ..).symm
      have hh := vertex_payment (degree := C.degree v) (ordinary := o) (exceptional := e)
        (exposed := decide (v ∈ C.exposed \ C.fives))
        (fun h => hsum.trans (Q.noLow v h)) (by have := Q.payerSlots v; omega)
        (fun h => P.weighted_slots G v (mem_exposed_nonfive_iff.mp (of_decide_eq_true h)).1)
        (fun h => Q.noExceptional v (of_decide_eq_false h))
        (fun h => Q.seven v (of_decide_eq_false h))
      simpa only [vpay, o, e, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
        add_assoc, decide_eq_true_eq] using hh
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ => hper v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at h
    simpa only [DiscCounts.excess, Nat.cast_sum, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm (50 : ℝ)] using h
  unfold DiscCounts.X
  linarith

namespace SectorIncidence

omit [Fintype O] in
/-- Marks on long face boundaries which were not already counted as deep fives
can be paid for by the individual corner occurrences. -/
theorem other_corners_cover (S : SectorIncidence C)
    (corners : ∀ f, C.corners f = Finset.univ.image (S.boundary f)) :
    (C.nontriangular \ C.deepFives).card ≤ S.otherCorners := by
  let eligible (f : F) := Finset.univ.filter (fun j => S.boundary f j ∉ C.deepFives)
  have hs : C.nontriangular \ C.deepFives ⊆ Finset.univ.biUnion
      (fun f => (eligible f).image (S.boundary f)) := by
    intro v hv
    obtain ⟨hv, hd⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨f, hf, hc⟩ := Finset.mem_biUnion.mp hv
    rw [corners f] at hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ (by simp [eligible, hd])⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum fun _ _ => Finset.card_image_le

end SectorIncidence

namespace DiscCounts

/-- Count each mark by the reason for marking it. The outer contribution
uses visits beyond the one required by each exposed vertex. -/
theorem marked_count320 (S : SectorIncidence C)
    (corners : ∀ f, C.corners f = Finset.univ.image (S.boundary f))
    (exposedOuter : C.exposed ⊆ C.outer) :
    (C.marked.card : ℝ) ≤ C.deepFives.card + C.multipleFives.card +
      (C.singleFives \ C.nontriangular).card + (C.exposed \ C.fives).card + C.excess +
      ((Fintype.card O : ℝ) - C.exposed.card) + S.otherCorners := by
  let covered := (((((C.deepFives ∪ C.multipleFives) ∪
    (C.singleFives \ C.nontriangular)) ∪ (C.exposed \ C.fives)) ∪ C.high) ∪
    (C.outer \ C.exposed)) ∪ (C.nontriangular \ C.deepFives)
  have hsub : C.marked ⊆ covered := by
    intro v hv
    have hf : v ∈ C.fives → v ∈ covered := by
      intro h
      by_cases hc : C.contact v = 0
      · simp only [covered, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨h, hc⟩))))))
      by_cases hm : 2 ≤ C.contact v
      · simp only [covered, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨h, hm⟩))))))
      have hs : C.contact v = 1 := by omega
      by_cases hn : v ∈ C.nontriangular
      · have hd : v ∉ C.deepFives := fun he => hc (Finset.mem_filter.mp he).2
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn, hd⟩)
      · have hp : v ∈ C.singleFives \ C.nontriangular :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨h, hs⟩, hn⟩
        simp [covered, hp]
    have he : v ∈ C.exposed → v ∈ covered := by
      intro h
      by_cases hh : v ∈ C.fives
      · exact hf hh
      · have hp := Finset.mem_sdiff.mpr ⟨h, hh⟩
        simp [covered, hp]
    simp only [marked, Finset.mem_union] at hv
    rcases hv with (((h | h) | (h | h)) | h)
    · exact hf h
    · simp [covered, h]
    · exact he h
    · by_cases hh : v ∈ C.exposed
      · exact he hh
      · have hp := Finset.mem_sdiff.mpr ⟨h, hh⟩
        simp [covered, hp]
    · by_cases hh : v ∈ C.deepFives
      · simp [covered, hh]
      · have hp := Finset.mem_sdiff.mpr ⟨h, hh⟩
        simp [covered, hp]
  have hsum := Finset.card_le_card hsub
  simp only [covered] at hsum
  have hu₁ := Finset.card_union_le C.deepFives C.multipleFives
  have hu₂ := Finset.card_union_le (C.deepFives ∪ C.multipleFives)
    (C.singleFives \ C.nontriangular)
  have hu₃ := Finset.card_union_le ((C.deepFives ∪ C.multipleFives) ∪
    (C.singleFives \ C.nontriangular)) (C.exposed \ C.fives)
  have hu₄ := Finset.card_union_le (((C.deepFives ∪ C.multipleFives) ∪
    (C.singleFives \ C.nontriangular)) ∪ (C.exposed \ C.fives)) C.high
  have hu₅ := Finset.card_union_le ((((C.deepFives ∪ C.multipleFives) ∪
    (C.singleFives \ C.nontriangular)) ∪ (C.exposed \ C.fives)) ∪ C.high) (C.outer \ C.exposed)
  have hu₆ := Finset.card_union_le (((((C.deepFives ∪ C.multipleFives) ∪
    (C.singleFives \ C.nontriangular)) ∪ (C.exposed \ C.fives)) ∪ C.high) ∪
    (C.outer \ C.exposed)) (C.nontriangular \ C.deepFives)
  have hcorners := S.other_corners_cover corners
  have hhigh := high_vertices_le_surplus Finset.univ C.degree
  have houter : C.outer.card ≤ Fintype.card O := by
    exact Finset.card_image_le.trans_eq Finset.card_univ
  have hout := Finset.card_sdiff_add_card_eq_card exposedOuter
  have hh : C.marked.card + C.exposed.card ≤ C.deepFives.card + C.multipleFives.card +
      (C.singleFives \ C.nontriangular).card + (C.exposed \ C.fives).card + C.excess +
      Fintype.card O + S.otherCorners := by
    unfold excess
    change C.high.card ≤ C.excess at hhigh
    unfold excess at hhigh
    omega
  have hh' : (C.marked.card : ℝ) + C.exposed.card ≤ C.deepFives.card + C.multipleFives.card +
      (C.singleFives \ C.nontriangular).card + (C.exposed \ C.fives).card + C.excess +
      Fintype.card O + S.otherCorners := by exact_mod_cast hh
  linarith

/-- Close the 320 estimate using the payment, visit, and triangular link counts. -/
theorem area320 (S : SectorIncidence C)
    (corners : ∀ f, C.corners f = Finset.univ.image (S.boundary f))
    (component : 1 ≤ C.components)
    (minimum : ∀ v, 5 ≤ C.degree v)
    (euler : (C.interiorEdges : ℝ) =
      3 * Fintype.card V - 3 * C.components - Fintype.card O - C.delta)
    (handshake : (∑ v, (C.degree v : ℝ)) = 2 * (C.interiorEdges : ℝ) + C.totalContact)
    (exposedOuter : C.exposed ⊆ C.outer)
    (charge : 106 * (C.deepFives.card : ℝ) ≤ 100 * C.X -
      44 * ((Fintype.card O : ℝ) - C.exposed.card) - 50 * (C.exposed \ C.fives).card -
      56 * max 0 ((S.otherCorners : ℝ) - C.longFaces))
    (contact : (C.singleFives.card : ℝ) + 2 * C.multipleFives.card +
      (∑ v, ((C.contact v - 2 : ℕ) : ℝ)) + (C.exposed \ C.fives).card ≤ C.totalContact)
    (single : ((C.singleFives \ C.nontriangular).card : ℝ) ≤
      (∑ v, ((C.contact v - 2 : ℕ) : ℝ)) + 2 * (C.exposed \ C.fives).card +
      2 * ((Fintype.card O : ℝ) - C.exposed.card))
    (links : (Fintype.card V : ℝ) ≤ 9 * C.marked.card + (4/3) * (C.X - C.deepFives.card)) :
    2.83 + (1 / 320 : ℝ) * Fintype.card V ≤ C.D := by
  have hmark := marked_count320 S corners exposedOuter
  have he : (C.exposed.card : ℝ) ≤ Fintype.card O := by
    exact_mod_cast (Finset.card_le_card exposedOuter).trans
      ((Finset.card_image_le (s := Finset.univ)).trans_eq Finset.card_univ)
  have hd : (C.D : ℝ) = 3 * C.components + C.X - C.deepFives.card := by
    have hdegrees := sum_degrees Finset.univ C.degree (fun v _ => minimum v)
    have hdegrees' : (∑ v, (C.degree v : ℝ)) + C.fives.card =
        6 * Fintype.card V + (C.excess : ℝ) := by exact_mod_cast hdegrees
    have hfive : (C.fives.card : ℝ) = C.deepFives.card + C.singleFives.card +
        C.multipleFives.card := by exact_mod_cast C.fives_partition
    have hexp : (C.exposed.card : ℝ) = C.singleFives.card + C.multipleFives.card +
        (C.exposed \ C.fives).card := by exact_mod_cast C.exposed_partition
    unfold DiscCounts.D DiscCounts.d DiscCounts.X
    linarith
  have hb : (C.totalContact : ℝ) = 2 * C.D + C.deepFives.card + C.singleFives.card +
      C.multipleFives.card - C.excess - 1.6 * C.longFaces := by
    have hdegrees := sum_degrees Finset.univ C.degree (fun v _ => minimum v)
    have hdegrees' : (∑ v, (C.degree v : ℝ)) + C.fives.card =
        6 * Fintype.card V + (C.excess : ℝ) := by exact_mod_cast hdegrees
    have hfive : (C.fives.card : ℝ) = C.deepFives.card + C.singleFives.card +
        C.multipleFives.card := by exact_mod_cast C.fives_partition
    unfold DiscCounts.D DiscCounts.d
    linarith
  let extraVisits : ℝ := Fintype.card O - C.exposed.card
  let Y := C.X - (C.deepFives.card : ℝ)
  let J := max 0 ((S.otherCorners : ℝ) - C.longFaces)
  have hj : (S.otherCorners : ℝ) - C.longFaces ≤ J := le_max_right _ _
  have hj₀ : (0 : ℝ) ≤ J := le_max_left _ _
  have hx : 0 ≤ C.X := by
    unfold DiscCounts.X
    linarith [Nat.cast_nonneg (α := ℝ) C.delta, Nat.cast_nonneg (α := ℝ) C.longFaces,
      Nat.cast_nonneg (α := ℝ) C.excess, Nat.cast_nonneg (α := ℝ) (C.exposed \ C.fives).card]
  change 106 * (C.deepFives.card : ℝ) ≤
    100 * C.X - 44 * extraVisits - 50 * (C.exposed \ C.fives).card - 56 * J at charge
  have hy : (0 : ℝ) ≤ Y := by
    dsimp [Y]
    linarith [Nat.cast_nonneg (α := ℝ) (C.exposed \ C.fives).card]
  have hmarks : (C.marked.card : ℝ) ≤
      6 * C.components + 2 * C.X + 2 * (C.exposed \ C.fives).card + 3 * extraVisits + J := by
    dsimp [extraVisits]
    linarith [Nat.cast_nonneg (α := ℝ) C.longFaces]
  have hU : (C.marked.card : ℝ) ≤ 6 * C.components + (106/3) * Y := by
    dsimp [Y, extraVisits] at *
    linarith [Nat.cast_nonneg (α := ℝ) (C.exposed \ C.fives).card]
  have hc : (1 : ℝ) ≤ C.components := by exact_mod_cast component
  dsimp [Y] at *
  linarith

end DiscCounts
end FiveMinus.Discharge
