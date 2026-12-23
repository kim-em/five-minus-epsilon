module

public import FiveMinus.ChargesPayers

@[expose] public section

/-! The local link rule for deep fives. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped BigOperators Classical

variable {V O F : Type*} [Fintype V]
variable {C : DiscCounts V O F} {S : SectorIncidence C}

/-- The complete position is bounded by two triangular sectors. Sector `i`
is between positions `i` and `i + 1`. -/
def SectorIncidence.Complete (S : SectorIncidence C) (w : V) (i : Fin 5) : Prop :=
  S.sector w (i + 4) = .triangle ∧ S.sector w i = .triangle

/-- The conclusion of splitting when one of the two opposite positions is
itself a five. -/
structure SplitContact (C : DiscCounts V O F) (a x b : V) : Prop where
  five : C.degree x = 5
  xContacts : C.contact x = 2
  leftExposed : 0 < C.contact a
  rightExposed : 0 < C.contact b
  sumContacts : 5 ≤ C.contact a + C.contact b

/-- The cyclic spokes of deep fives. A five with a single gap is numbered
starting with that gap. The two rotation incidences describe the same
triangles seen from the payer end of the paid edge. -/
structure DeepLinks (C : DiscCounts V O F) (S : SectorIncidence C) where
  link : V → Fin 5 → V
  next : ∀ v, Equiv.Perm (InteriorNeighbor C v)
  linkInjective : ∀ w ∈ C.deepFives, Function.Injective (link w)
  adjacent : ∀ w ∈ C.deepFives, ∀ i, link w i ∈ C.neighbors w
  triangular : ∀ w ∈ C.deepFives, ∀ i, S.sector w i = .triangle →
    link w (i + 1) ∈ C.neighbors (link w i)
  singleGap : ∀ w ∈ C.deepFives, (S.gapPositions w).card = 1 → S.sector w 0 ≠ .triangle
  completeAtPayer : ∀ v (w : InteriorNeighbor C v), w.val ∈ C.deepFives → ∀ i, link w.val i = v →
    S.Complete w.val i →
      (next v w).val ∈ C.neighbors w.val ∧ ((next v).symm w).val ∈ C.neighbors w.val
  twiceAroundSeven : ∀ v, C.degree v = 7 → C.contact v = 0 → ∀ w,
    next v (next v w) ≠ w
  noSix : ∀ w ∈ C.deepFives, ∀ i, S.Complete w i → C.degree (link w i) ≠ 6
  split : ∀ w ∈ C.deepFives, ∀ i, S.Complete w i →
    (C.degree (link w (i + 2)) = 5 ∨ C.degree (link w (i + 3)) = 5) →
    SplitContact C (link w (i + 4)) (link w i) (link w (i + 1))

namespace DeepLinks

variable (L : DeepLinks C S) (G : InteriorGraph C)
variable {w : V}

include G in
theorem link_eq_neighbors (hw : w ∈ C.deepFives) :
    Finset.univ.image (L.link w) = C.neighbors w := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact L.adjacent w hw i
  · rw [Finset.card_image_of_injective _ (L.linkInjective w hw)]
    obtain ⟨hf, hc⟩ := mem_deepFives_iff.mp hw
    have hdeg := G.degreeEq w
    simp
    omega

theorem noGaps_complete (h : (S.gapPositions w).card = 0) (i : Fin 5) : S.Complete w i := by
  have tri (j : Fin 5) : S.sector w j = .triangle := by
    by_contra hj
    have hmem : j ∈ S.gapPositions w := by simp [SectorIncidence.gapPositions, hj]
    rw [Finset.card_eq_zero.mp h] at hmem
    exact Finset.notMem_empty _ hmem
  exact ⟨tri _, tri _⟩

include L in
theorem oneGap_triangle (hw : w ∈ C.deepFives) (h : (S.gapPositions w).card = 1)
    (j : Fin 5) (hj : j ≠ 0) : S.sector w j = .triangle := by
  have h₀ : (0 : Fin 5) ∈ S.gapPositions w := by
    simpa [SectorIncidence.gapPositions] using L.singleGap w hw h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hi₀ : i = 0 := by
    rw [hi] at h₀
    exact (Finset.mem_singleton.mp h₀).symm
  by_contra hj'
  have hmem : j ∈ S.gapPositions w := by simp [SectorIncidence.gapPositions, hj']
  rw [hi, hi₀] at hmem
  exact hj (Finset.mem_singleton.mp hmem)

include L in
theorem oneGap_complete (hw : w ∈ C.deepFives) (h : (S.gapPositions w).card = 1)
    (i : Fin 5) (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) : S.Complete w i := by
  refine ⟨L.oneGap_triangle hw h _ ?_, L.oneGap_triangle hw h i hi₀⟩
  fin_cases i <;> simp_all

include G in
theorem no_five_in_triangle_chain (hw : w ∈ C.deepFives) (i : Fin 5)
    (h₁ : S.sector w i = .triangle) (h₂ : S.sector w (i + 1) = .triangle) :
    ¬ (C.degree (L.link w i) = 5 ∧ C.degree (L.link w (i + 1)) = 5 ∧
      C.degree (L.link w (i + 2)) = 5) := by
  rintro ⟨ha, hb, hc⟩
  have hne (j : Fin 5) : w ≠ L.link w j := by
    intro he
    have hn := L.adjacent w hw j
    exact G.loopless w (by simpa only [← he] using hn)
  have hdistinct {j k : Fin 5} (hj : j ≠ k) : L.link w j ≠ L.link w k :=
    fun he => hj (L.linkInjective w hw he)
  have h₁₂ : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have hAdj := L.triangular w hw (i + 1) h₂
  rw [h₁₂] at hAdj
  exact G.noFour w (L.link w i) (L.link w (i + 1)) (L.link w (i + 2))
    (hne _) (hne _) (hne _) (hdistinct (by fin_cases i <;> decide))
    (hdistinct (by fin_cases i <;> decide)) (hdistinct (by fin_cases i <;> decide))
    (L.adjacent w hw i) (L.triangular w hw i h₁) hAdj
    (G.symmetric w _ (L.adjacent w hw _)) (mem_deepFives_iff.mp hw).1 ha hb hc

include G in
theorem no_gap_no_five (hw : w ∈ C.deepFives) (h : (S.gapPositions w).card = 0) :
    ∀ i, C.degree (L.link w i) ≠ 5 := by
  apply no_gap_neighbor_fives (fun i => C.degree (L.link w i) = 5)
  · intro i hi
    exact (L.split w hw i (noGaps_complete h i) (Or.inl hi)).five
  · exact L.no_five_in_triangle_chain G hw 0 (noGaps_complete h 0).2 (noGaps_complete h 1).2

theorem one_gap_fives (hw : w ∈ C.deepFives) (h : (S.gapPositions w).card = 1) :
    (C.degree (L.link w 2) = 5 ∧ C.degree (L.link w 4) = 5) ∨
      (C.degree (L.link w 0) ≠ 5 ∧ C.degree (L.link w 1) ≠ 5 ∧
       C.degree (L.link w 2) ≠ 5 ∧ C.degree (L.link w 4) ≠ 5) := by
  apply one_gap_neighbor_fives (fun i => C.degree (L.link w i) = 5)
  intro i hi₀ hi₁ hi
  exact (L.split w hw i (L.oneGap_complete hw h i hi₀ hi₁) hi).five

include G in
theorem extraordinary (hw : w ∈ C.deepFives) (h : (S.gapPositions w).card = 1)
    (h₂ : C.degree (L.link w 2) = 5) :
    SplitContact C (L.link w 1) (L.link w 2) (L.link w 3) ∧
      SplitContact C (L.link w 3) (L.link w 4) (L.link w 0) ∧ C.degree (L.link w 3) ≠ 5 := by
  have h₄ : C.degree (L.link w 4) = 5 := by
    rcases L.one_gap_fives hw h with hp | hp
    · exact hp.2
    · exact (hp.2.2.1 h₂).elim
  have split₂ := L.split w hw 2 (L.oneGap_complete hw h 2 (by decide) (by decide)) (Or.inl h₄)
  have split₄ := L.split w hw 4 (L.oneGap_complete hw h 4 (by decide) (by decide)) (Or.inr h₂)
  refine ⟨split₂, split₄, ?_⟩
  intro h₃
  exact L.no_five_in_triangle_chain G hw 2 (L.oneGap_triangle hw h 2 (by decide))
    (L.oneGap_triangle hw h 3 (by decide)) ⟨h₂, h₃, h₄⟩

/-- The ordinary no-gap charges use all five positions. One-gap charges
use positions two and four, except that a five at position two switches
the single payment to position three. -/
def positionKind (w : V) (i : Fin 5) : PaymentKind :=
  if (S.gapPositions w).card = 0 then .noGap
  else if (S.gapPositions w).card = 1 then
    if C.degree (L.link w 2) = 5 then
      if i = 3 then .exceptional else .none
    else if i = 2 ∨ i = 4 then .oneGap else .none
  else .none

def payerKind (w v : V) : PaymentKind :=
  if h : ∃ i, L.link w i = v then L.positionKind w (Classical.choose h) else .none

theorem payerKind_at (hw : w ∈ C.deepFives) (i : Fin 5) :
    L.payerKind w (L.link w i) = L.positionKind w i := by
  unfold payerKind
  split
  next h =>
    have he := L.linkInjective w hw (Classical.choose_spec h)
    rw [he]
  next h => exact (h ⟨i, rfl⟩).elim

theorem payerKind_exists {v : V} (h : L.payerKind w v ≠ .none) :
    ∃ i, L.link w i = v := by
  unfold payerKind at h
  split at h
  · assumption
  · exact (h rfl).elim

theorem position_cases {i : Fin 5} (hpay : L.positionKind w i ≠ .none) :
    (S.gapPositions w).card = 0 ∨
      ((S.gapPositions w).card = 1 ∧
        ((C.degree (L.link w 2) = 5 ∧ i = 3) ∨
        (C.degree (L.link w 2) ≠ 5 ∧ (i = 2 ∨ i = 4)))) := by
  unfold positionKind at hpay
  split at hpay
  next h => exact Or.inl h
  next hzero =>
    split at hpay
    next hone =>
      refine Or.inr ⟨hone, ?_⟩
      split at hpay
      next hf =>
        exact Or.inl ⟨hf, by split at hpay <;> tauto⟩
      next hf =>
        exact Or.inr ⟨hf, by split at hpay <;> tauto⟩
    next h => exact (hpay rfl).elim

theorem position_exceptional {i : Fin 5} (hpay : L.positionKind w i = .exceptional) :
    (S.gapPositions w).card = 1 ∧ C.degree (L.link w 2) = 5 ∧ i = 3 := by
  rcases L.position_cases (fun h => by rw [h] at hpay; contradiction) with hz | ⟨hone, hf | hf⟩
  · simp [positionKind, hz] at hpay
  · exact ⟨hone, hf.1, hf.2⟩
  · simp [positionKind, hone, hf.1, hf.2] at hpay

theorem paid_complete (hw : w ∈ C.deepFives) {i : Fin 5} (hpay : L.positionKind w i ≠ .none) :
    S.Complete w i := by
  rcases L.position_cases hpay with h | ⟨h, ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩⟩
  · exact noGaps_complete h _
  all_goals exact L.oneGap_complete hw h _ (by decide) (by decide)

include G in
theorem paid_high (minimum : ∀ v, 5 ≤ C.degree v) (hw : w ∈ C.deepFives)
    {i : Fin 5} (hpay : L.positionKind w i ≠ .none) : 7 ≤ C.degree (L.link w i) := by
  have hmin := minimum (L.link w i)
  have hnotSix := L.noSix w hw i (L.paid_complete hw hpay)
  have hnotFive : C.degree (L.link w i) ≠ 5 := by
    rcases L.position_cases hpay with h | ⟨h, ⟨hf, rfl⟩ | ⟨hf, rfl | rfl⟩⟩
    · exact L.no_gap_no_five G hw h _
    · exact (L.extraordinary G hw h hf).2.2
    · exact hf
    · rcases L.one_gap_fives hw h with bad | good
      · exact (hf bad.1).elim
      · exact good.2.2.2
  omega

theorem exceptional_vertex (hw : w ∈ C.deepFives) {v : V} (hpay : L.payerKind w v = .exceptional) :
    (S.gapPositions w).card = 1 ∧ C.degree (L.link w 2) = 5 ∧ v = L.link w 3 := by
  obtain ⟨i, rfl⟩ := L.payerKind_exists (fun he => by rw [he] at hpay; contradiction)
  rw [L.payerKind_at hw] at hpay
  obtain ⟨h, hf, rfl⟩ := L.position_exceptional hpay
  exact ⟨h, hf, rfl⟩

include G in
theorem flank_neighbors (hw : w ∈ C.deepFives) {i : Fin 5} (hcomplete : S.Complete w i)
    (split : SplitContact C (L.link w (i + 4)) (L.link w i) (L.link w (i + 1))) :
    C.neighbors (L.link w i) = {w, L.link w (i + 4), L.link w (i + 1)} := by
  have hprev : (i + 4) + 1 = i := by fin_cases i <;> decide
  have ha := L.triangular w hw (i + 4) hcomplete.1
  rw [hprev] at ha
  have hb := L.triangular w hw i hcomplete.2
  have hwi := L.adjacent w hw i
  have hsub : {w, L.link w (i + 4), L.link w (i + 1)} ⊆ C.neighbors (L.link w i) := by
    apply Finset.insert_subset (G.symmetric _ _ hwi)
    apply Finset.insert_subset (G.symmetric _ _ ha)
    exact Finset.singleton_subset_iff.mpr hb
  have hne : L.link w (i + 4) ≠ L.link w (i + 1) :=
    fun he => (by fin_cases i <;> decide : i + 4 ≠ i + 1) (L.linkInjective w hw he)
  have hwne (j : Fin 5) : w ≠ L.link w j := by
    intro h
    have hn := L.adjacent w hw j
    exact G.loopless w (by simpa only [← h] using hn)
  have hcard : ({w, L.link w (i + 4), L.link w (i + 1)} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne
    · simp [hwne]
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hdeg := G.degreeEq (L.link w i)
  rw [hcard]
  have := split.five
  have := split.xContacts
  omega

include G in
theorem unique_deep_neighbor (hw : w ∈ C.deepFives) {i : Fin 5}
    (hcomplete : S.Complete w i)
    (split : SplitContact C (L.link w (i + 4)) (L.link w i) (L.link w (i + 1)))
    {b : V} (hb : b ∈ C.deepFives) (hnb : b ∈ C.neighbors (L.link w i)) : w = b := by
  rw [L.flank_neighbors G hw hcomplete split] at hnb
  have hz := (mem_deepFives_iff.mp hb).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
  obtain h | h | h := hnb
  · exact h.symm
  · have := split.leftExposed
    rw [h] at hz
    omega
  · have := split.rightExposed
    rw [h] at hz
    omega

/-- Read off the payer conditions from the link rule and the splitting
conclusions. -/
def allocation (minimum : ∀ v, 5 ≤ C.degree v) : PayerAllocation C where
  kind := L.payerKind
  next := L.next
  flanks := fun w _ => {L.link w 2, L.link w 4}
  adjacent := by
    intro v w hw hp
    obtain ⟨i, rfl⟩ := L.payerKind_exists hp
    exact G.symmetric _ _ (L.adjacent w hw i)
  high := by
    intro v w hw hp
    obtain ⟨i, rfl⟩ := L.payerKind_exists hp
    rw [L.payerKind_at hw] at hp
    exact L.paid_high G minimum hw hp
  complete := by
    intro v w hw hp
    obtain ⟨i, hi⟩ := L.payerKind_exists hp
    apply L.completeAtPayer v w hw i hi
    have hpay : L.payerKind w.val (L.link w.val i) ≠ .none := fun h => hp (by simpa only [hi] using h)
    rw [L.payerKind_at hw] at hpay
    exact L.paid_complete hw hpay
  loneFive := by
    intro v w hv hw hp a ha b hb hfa hfb
    obtain ⟨i, rfl⟩ := L.payerKind_exists hp
    rw [L.payerKind_at hw] at hp
    rw [← L.link_eq_neighbors G hw] at ha hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    rcases L.position_cases hp with h | ⟨h, ⟨hf, rfl⟩ | ⟨hf, hi⟩⟩
    · exact (L.no_gap_no_five G hw h _ hfa).elim
    · have := (L.extraordinary G hw h hf).1.rightExposed
      omega
    · have hgood := (L.one_gap_fives hw h).resolve_left fun bad => hf bad.1
      have onlyThree (j : Fin 5) (hj : C.degree (L.link w j) = 5) : j = 3 := by
        rcases hgood with ⟨h₀, h₁, h₂, h₄⟩
        fin_cases j <;> simp_all
      rw [onlyThree j hfa, onlyThree k hfb]
  exceptionalExposed := by
    intro v w hw hp
    obtain ⟨h, hf, rfl⟩ := L.exceptional_vertex hw hp
    exact (L.extraordinary G hw h hf).1.rightExposed
  twoFlanks := by
    intro v w hw hp
    have hne : L.link w 2 ≠ L.link w 4 := fun h =>
      (by decide : (2 : Fin 5) ≠ 4) (L.linkInjective w hw h)
    rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
  flankAdjacent := by
    intro v w hw hp
    obtain ⟨h, _, rfl⟩ := L.exceptional_vertex hw hp
    apply Finset.insert_subset
      (G.symmetric _ _ (L.triangular w hw 2 (L.oneGap_triangle hw h 2 (by decide))))
    exact Finset.singleton_subset_iff.mpr (L.triangular w hw 3 (L.oneGap_triangle hw h 3 (by decide)))
  flankExposed := by
    intro v w hw hp a ha
    obtain ⟨h, hf, _⟩ := L.exceptional_vertex hw hp
    obtain ⟨split₂, split₄, _⟩ := L.extraordinary G hw h hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · have := split₂.xContacts
      omega
    · have := split₄.xContacts
      omega
  flankRecipient := by
    intro v w hw hp a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact G.symmetric _ _ (L.adjacent w hw 2)
    · exact G.symmetric _ _ (L.adjacent w hw 4)
  flankOwner := by
    intro v w hw hp a ha b hb hba
    obtain ⟨h, hf, _⟩ := L.exceptional_vertex hw hp
    obtain ⟨split₂, split₄, _⟩ := L.extraordinary G hw h hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact L.unique_deep_neighbor G hw
        (L.oneGap_complete hw h 2 (by decide) (by decide)) split₂ hb hba
    · exact L.unique_deep_neighbor G hw
        (L.oneGap_complete hw h 4 (by decide) (by decide)) split₄ hb hba

theorem position_count (hw : w ∈ C.deepFives) (positions : Finset (Fin 5))
    (k : PaymentKind) (h : ∀ i ∈ positions, L.positionKind w i = k) :
    positions.card ≤ ∑ v, (if L.payerKind w v = k then 1 else 0 : ℕ) := by
  classical
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (L.link w) _ (L.linkInjective w hw).injOn
  intro i hi
  simp [L.payerKind_at hw i, h i hi]

variable [Fintype O] [Fintype F]

/-- Construct all the discharging payments. -/
def localCharges (minimum : ∀ v, 5 ≤ C.degree v) : C.LocalCharges := by
  let P := L.allocation G minimum
  refine {
    outerGaps := fun w => (S.outerPositions w).card
    boundedGaps := fun f w => (S.facePositions f w).card
    noGap := P.pay .noGap
    oneGap := P.pay .oneGap
    exceptional := P.pay .exceptional
    outerSlots := S.outer_slots
    boundedSlots := S.bounded_slots_le_length
    fourCorners := S.quadrilateral_slots G
    recipient := ?_
    payerSlots := fun v => (P.recipient_count v).le.trans (P.recipients_card_le G v)
    noLow := fun v hv => (P.recipient_count v).trans (P.recipients_of_low_degree v hv)
    interiorSlots := fun v hv => (P.recipient_count v).le.trans
      (P.exposed_recipients_card_le G v (mem_exposed_nonfive_iff.mp hv).1)
    triples := ?_
    noExceptional := fun v hv => (P.exceptional_count v).trans (P.exceptional_of_unexposed v hv)
    seven := ?_ }
  · intro w hw
    rw [← S.count_gaps w]
    by_cases hzero : (S.gapPositions w).card = 0
    · refine Or.inr (Or.inl ⟨hzero, ?_⟩)
      have h := L.position_count hw Finset.univ .noGap
        (by intro i _; simp [positionKind, hzero])
      simpa [P, allocation, PayerAllocation.pay] using h
    by_cases hone : (S.gapPositions w).card = 1
    · by_cases hf : C.degree (L.link w 2) = 5
      · refine Or.inr (Or.inr (Or.inr ⟨hone, ?_⟩))
        have h := L.position_count hw {3} .exceptional (by
          intro i hi
          obtain rfl := Finset.mem_singleton.mp hi
          simp [positionKind, hone, hf])
        simpa [P, allocation, PayerAllocation.pay] using h
      · refine Or.inr (Or.inr (Or.inl ⟨hone, ?_⟩))
        have h := L.position_count hw {2, 4} .oneGap (by
          intro i hi
          have hi' : i = 2 ∨ i = 4 := by simpa using hi
          simp [positionKind, hone, hf, hi'])
        have hcard : ({(2 : Fin 5), 4} : Finset (Fin 5)).card = 2 := by decide
        rw [hcard] at h
        exact h
    · exact Or.inl (by omega)
  · intro v hv
    rw [P.exceptional_count]
    exact P.triple_packing G v (mem_exposed_nonfive_iff.mp hv).1
  · intro v hv hseven
    have hd : C.contact v = 0 := by
      by_contra! hn
      exact hv (mem_exposed_nonfive_iff.mpr ⟨by omega, by omega⟩)
    exact (P.ordinary_count_le v).trans
      (P.seven_packing G v hseven hd (L.twiceAroundSeven v hseven hd))

end DeepLinks

end FiveMinus.Discharge
