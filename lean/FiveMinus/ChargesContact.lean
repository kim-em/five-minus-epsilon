module

public import FiveMinus.ChargesCritical

@[expose] public section

/-! Counting rim contacts and outer visits in the perimeter-restricted area bound. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped Classical

variable {V O F : Type*} [Fintype V] [Fintype O] [Fintype F]
variable {C : DiscCounts V O F}

/-- Applying the two splits forces two contacts at both middle positions
and at least three at both adjacent outer visits. -/
theorem SingleVisit.adjacent_contacts {i : O} (S : SingleVisit C i)
    (bad : C.D < 2.83 + (1 / 320 : ℝ) * Fintype.card V)
    (left : C.visit (C.next i) ∈ C.exposed ∩ C.fives)
    (right : C.visit (C.next.symm i) ∈ C.exposed ∩ C.fives) :
    3 ≤ C.contact (C.visit (C.next i)) ∧ 3 ≤ C.contact (C.visit (C.next.symm i)) := by
  rw [S.left] at left ⊢
  rw [S.right] at right ⊢
  have hleft : C.degree (S.link 0) = 5 := by simpa [DiscCounts.fives] using (Finset.mem_inter.mp left).2
  have hright : C.degree (S.link 3) = 5 := by simpa [DiscCounts.fives] using (Finset.mem_inter.mp right).2
  obtain ⟨_, ht, _, _, hsumt⟩ := ((S.atTwo.restrictions bad).2 hright)
  obtain ⟨_, hh, _, _, hsumh⟩ := ((S.atThree.restrictions bad).2 hleft)
  omega

namespace DiscCounts

omit [Fintype O] [Fintype F] in
/-- Subtract the two basic contacts of each multiple-contact five separately
from the first contact at every exposed nonfive. -/
theorem contact_budget :
    C.singleFives.card + 2 * C.multipleFives.card +
      (∑ v, (C.contact v - 2)) + (C.exposed \ C.fives).card ≤ C.totalContact := by
  unfold totalContact
  rw [show C.singleFives = Finset.univ.filter
    (fun v => C.degree v = 5 ∧ C.contact v = 1) by simp [singleFives, fives, Finset.filter_filter],
    show C.multipleFives = Finset.univ.filter
    (fun v => C.degree v = 5 ∧ 2 ≤ C.contact v) by simp [multipleFives, fives, Finset.filter_filter]]
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have he : C.exposed \ C.fives = Finset.univ.filter fun v => 0 < C.contact v ∧ C.degree v ≠ 5 := by
    ext v
    simp [exposed, fives]
  rw [he, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  by_cases hd : C.degree v = 5
  · by_cases h₁ : C.contact v = 1
    · simp [hd, h₁]
    · by_cases h₂ : 2 ≤ C.contact v
      · simp [hd, h₁, h₂]
      · simp [hd, h₁, h₂]
  · by_cases hc : 0 < C.contact v
    · simp [hd, hc]
    · simp [hd, hc]

/-- A repeated single-contact five uses one extra visit. Each remaining
single-contact five away from bounded long faces either uses a neighbouring
visit at a nonfive or a deep vertex, or uses a visit at a five with at least
three contacts. -/
theorem single_contacts_le
    (covered : C.exposed ⊆ C.outer)
    (adjacent : ∀ i, C.visit i ∈ C.singleFives → C.visit i ∉ repeatedVertices C.visit →
      C.visit i ∉ C.nontriangular →
      C.visit (C.next i) ∈ C.exposed ∩ C.fives →
      C.visit (C.next.symm i) ∈ C.exposed ∩ C.fives →
      3 ≤ C.contact (C.visit (C.next i)) ∧ 3 ≤ C.contact (C.visit (C.next.symm i))) :
    (C.singleFives \ C.nontriangular).card ≤ (∑ v, (C.contact v - 2)) +
      2 * (C.exposed \ C.fives).card + 2 * (Fintype.card O - C.exposed.card) := by
  let bad := Finset.univ.filter fun i => C.visit i ∉ C.exposed ∩ C.fives
  let rich := Finset.univ.filter fun i => C.visit i ∈ C.fives ∧ 3 ≤ C.contact (C.visit i)
  let repeated := C.singleFives.filter fun v => v ∈ repeatedVertices C.visit
  let before := bad.image fun i => C.visit (C.next.symm i)
  let after := bad.image fun i => C.visit (C.next i)
  let richBefore := rich.image fun i => C.visit (C.next.symm i)
  have cover : C.singleFives \ C.nontriangular ⊆ ((repeated ∪ before) ∪ after) ∪ richBefore := by
    intro v hv
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hv
    have hx : v ∈ C.exposed := by simp [exposed, (mem_singleFives_iff.mp hs).2]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (covered hx)
    by_cases hr : C.visit i ∈ repeatedVertices C.visit
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hr⟩)))
    by_cases hnext : C.visit (C.next i) ∈ C.exposed ∩ C.fives
    · by_cases hprev : C.visit (C.next.symm i) ∈ C.exposed ∩ C.fives
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨C.next i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hnext).2,
            (adjacent i hs hr hn hnext hprev).1⟩, by simp⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨C.next.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩, by simp⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨C.next i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩, by simp⟩
  have hcover := Finset.card_le_card cover
  have h₁ := Finset.card_union_le repeated before
  have h₂ := Finset.card_union_le (repeated ∪ before) after
  have h₃ := Finset.card_union_le ((repeated ∪ before) ∪ after) richBefore
  have hbefore : before.card ≤ bad.card := Finset.card_image_le
  have hafter : after.card ≤ bad.card := Finset.card_image_le
  have hrichBefore : richBefore.card ≤ rich.card := Finset.card_image_le
  let visits (v : V) := (Finset.univ.filter fun i => C.visit i = v).card
  have hvisits : Fintype.card O = ∑ v, visits v := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have countVisits (p : V → Prop) [DecidablePred p] :
      (Finset.univ.filter fun i => p (C.visit i)).card = ∑ v, if p v then visits v else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := C.visit) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : p v
    · have hall : (Finset.univ.filter fun i => p (C.visit i)).filter
          (fun i => C.visit i = v) = Finset.univ.filter (fun i => C.visit i = v) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨h.symm ▸ hv, h⟩⟩
      simp [hall, hv, visits]
    · have hempty : (Finset.univ.filter fun i => p (C.visit i)).filter
          (fun i => C.visit i = v) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun ⟨hh, he⟩ => hv (he ▸ hh)
      simp [hempty, hv]
  have hbad : bad.card = ∑ v, if v ∉ C.exposed ∩ C.fives then visits v else 0 := by
    have h := countVisits fun v => v ∉ C.exposed ∩ C.fives
    simpa only [bad] using h
  have hrich : rich.card = ∑ v, if v ∈ C.fives ∧ 3 ≤ C.contact v then visits v else 0 := by
    have h := countVisits fun v => v ∈ C.fives ∧ 3 ≤ C.contact v
    simpa only [rich] using h
  have hrep : repeated.card = ∑ v,
      if v ∈ C.singleFives ∧ v ∈ repeatedVertices C.visit then 1 else 0 := by
    rw [show repeated = Finset.univ.filter
      (fun v => v ∈ C.singleFives ∧ v ∈ repeatedVertices C.visit) by ext v; simp [repeated],
      Finset.card_filter]
  have hexposed : C.exposed.card = ∑ v, if v ∈ C.exposed then 1 else 0 := by
    rw [← Finset.card_filter]
    simp
  have hnonfive : (C.exposed \ C.fives).card = ∑ v, if v ∈ C.exposed ∧ v ∉ C.fives then 1 else 0 := by
    rw [show C.exposed \ C.fives = Finset.univ.filter
      (fun v => v ∈ C.exposed ∧ v ∉ C.fives) by ext v; simp, Finset.card_filter]
  have hc : repeated.card + 2 * bad.card + rich.card + 2 * C.exposed.card ≤
      (∑ v, (C.contact v - 2)) + 2 * (C.exposed \ C.fives).card + 2 * Fintype.card O := by
    rw [hrep, hbad, hrich, hexposed, hnonfive, hvisits]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    have hx : v ∈ C.exposed ↔ 0 < C.contact v := by simp [exposed]
    have hp : v ∈ C.exposed → 1 ≤ visits v := by
      intro hv
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (covered hv)
      exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hr : v ∈ repeatedVertices C.visit → 2 ≤ visits v := fun h => (Finset.mem_filter.mp h).2
    by_cases hv : v ∈ C.exposed
    · have hpositive := hp hv
      by_cases hf : v ∈ C.fives
      · by_cases hs : v ∈ C.singleFives
        · have hone := (mem_singleFives_iff.mp hs).2
          by_cases hre : v ∈ repeatedVertices C.visit
          · have htwo := hr hre
            simp [hv, hf, hs, hre, hone]
            omega
          · simp [hv, hf, hs, hre, hone]
            omega
        · by_cases hm : 3 ≤ C.contact v
          · simp [hv, hf, hs, hm]
            omega
          · simp [hv, hf, hs, hm]
            omega
      · have hs : v ∉ C.singleFives := fun h => hf (Finset.mem_filter.mp h).1
        simp [hv, hf, hs]
        omega
    · have hz : C.contact v = 0 := Nat.eq_zero_of_not_pos (fun h => hv (hx.mpr h))
      have hs : v ∉ C.singleFives := fun h => by
        have := (mem_singleFives_iff.mp h).2
        omega
      simp [hv, hs, hz]
  omega

end DiscCounts

end FiveMinus.Discharge
