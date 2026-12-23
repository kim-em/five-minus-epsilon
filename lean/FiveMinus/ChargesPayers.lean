module

public import FiveMinus.Charges

@[expose] public section

/-! Counting the payments made by a vertex from its cyclic link. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped BigOperators Classical

variable {V O F : Type*} [Fintype V]
variable {C : DiscCounts V O F}

/-- A recipient takes at most one payment from any particular neighbour. -/
inductive PaymentKind where
  | none
  | noGap
  | oneGap
  | exceptional
  deriving DecidableEq

abbrev InteriorNeighbor (C : DiscCounts V O F) (v : V) := {w // w ∈ C.neighbors v}

/-- The conditions seen at the paying vertex. Each paid edge has triangles on
both sides, and the exceptional recipients have two exposed flanks. -/
structure PayerAllocation (C : DiscCounts V O F) [Fintype V] where
  kind : V → V → PaymentKind
  next : ∀ v, Equiv.Perm (InteriorNeighbor C v)
  flanks : V → V → Finset V
  adjacent : ∀ v w, w ∈ C.deepFives → kind w v ≠ .none → w ∈ C.neighbors v
  high : ∀ v w, w ∈ C.deepFives → kind w v ≠ .none → 7 ≤ C.degree v
  complete : ∀ v (w : InteriorNeighbor C v), w.val ∈ C.deepFives → kind w.val v ≠ .none →
    (next v w).val ∈ C.neighbors w.val ∧ ((next v).symm w).val ∈ C.neighbors w.val
  loneFive : ∀ v w, C.contact v = 0 → w ∈ C.deepFives → kind w v ≠ .none →
    ∀ a ∈ C.neighbors w, ∀ b ∈ C.neighbors w, C.degree a = 5 → C.degree b = 5 → a = b
  exceptionalExposed : ∀ v w, w ∈ C.deepFives → kind w v = .exceptional → 0 < C.contact v
  twoFlanks : ∀ v w, w ∈ C.deepFives → kind w v = .exceptional → (flanks w v).card = 2
  flankAdjacent : ∀ v w, w ∈ C.deepFives → kind w v = .exceptional → flanks w v ⊆ C.neighbors v
  flankExposed : ∀ v w, w ∈ C.deepFives → kind w v = .exceptional →
    ∀ a ∈ flanks w v, 0 < C.contact a
  flankRecipient : ∀ v w, w ∈ C.deepFives → kind w v = .exceptional →
    ∀ a ∈ flanks w v, w ∈ C.neighbors a
  flankOwner : ∀ v w, w ∈ C.deepFives → kind w v = .exceptional →
    ∀ a ∈ flanks w v, ∀ b ∈ C.deepFives, b ∈ C.neighbors a → w = b

namespace PayerAllocation

variable (P : PayerAllocation C)

def recipients (v : V) : Finset V := C.deepFives.filter fun w => P.kind w v ≠ .none

def exceptionalRecipients (v : V) : Finset V :=
  C.deepFives.filter fun w => P.kind w v = .exceptional

def ordinaryRecipients (v : V) : Finset V := (P.recipients v) \ (P.exceptionalRecipients v)

def pay (k : PaymentKind) (v w : V) : ℕ := if P.kind w v = k then 1 else 0

theorem recipient_count (v : V) :
    (∑ w ∈ C.deepFives, (P.pay .noGap v w + P.pay .oneGap v w + P.pay .exceptional v w)) =
      (P.recipients v).card := by
  rw [recipients, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro w _
  cases h : P.kind w v <;> simp [pay, h]

theorem exceptional_count (v : V) :
    (∑ w ∈ C.deepFives, P.pay .exceptional v w) = (P.exceptionalRecipients v).card := by
  rw [exceptionalRecipients, Finset.card_filter]
  rfl

theorem ordinary_count_le (v : V) :
    (∑ w ∈ C.deepFives, (P.pay .noGap v w + P.pay .oneGap v w)) ≤ (P.recipients v).card := by
  rw [← P.recipient_count]
  exact Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _

theorem recipients_subset_neighbors (v : V) : P.recipients v ⊆ C.neighbors v := by
  intro w hw
  obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
  exact P.adjacent v w hw hp

theorem recipients_card_le (G : InteriorGraph C) (v : V) :
    (P.recipients v).card ≤ C.degree v :=
  (Finset.card_le_card (P.recipients_subset_neighbors v)).trans (G.neighborCount v)

theorem recipients_of_low_degree (v : V) (h : C.degree v ≤ 6) : (P.recipients v).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
  have := P.high v w hw hp
  omega

theorem exposed_recipients_card_le (G : InteriorGraph C) (v : V) (h : 0 < C.contact v) :
    (P.recipients v).card ≤ C.degree v - 1 := by
  have hcard := Finset.card_le_card (P.recipients_subset_neighbors v)
  have hdeg := G.degreeEq v
  omega

theorem exceptional_of_unexposed (v : V) (hv : v ∉ C.exposed \ C.fives) :
    (P.exceptionalRecipients v).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
  apply hv
  refine mem_exposed_nonfive_iff.mpr ⟨P.exceptionalExposed v w hw hp, ?_⟩
  have hhigh := P.high v w hw (by simp [hp])
  omega

theorem triple_packing (G : InteriorGraph C) (v : V) (hv : 0 < C.contact v) :
    3 * (P.exceptionalRecipients v).card ≤ C.degree v - 1 := by
  let triple (w : V) := insert w (P.flanks w v)
  have inside (w : V) (hw : w ∈ P.exceptionalRecipients v) :
      triple w ⊆ C.neighbors v := by
    obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
    exact Finset.insert_subset (P.adjacent v w hw (by simp [hp])) (P.flankAdjacent v w hw hp)
  have size (w : V) (hw : w ∈ P.exceptionalRecipients v) : (triple w).card = 3 := by
    obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
    have hzero := (mem_deepFives_iff.mp hw).2
    have hout : w ∉ P.flanks w v := by
      intro h
      have := P.flankExposed v w hw hp w h
      omega
    dsimp only [triple]
    rw [Finset.card_insert_of_notMem hout, P.twoFlanks v w hw hp]
  have disjoint : (P.exceptionalRecipients v : Set V).PairwiseDisjoint triple := by
    intro w hw w' hw' hne
    obtain ⟨hw, hp⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw', hp'⟩ := Finset.mem_filter.mp hw'
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp ha' with h | ha'
      · exact hne h
      · have h₁ := (mem_deepFives_iff.mp hw).2
        have h₂ := P.flankExposed v w' hw' hp' a ha'
        omega
    · rcases Finset.mem_insert.mp ha' with rfl | ha'
      · have h₁ := (mem_deepFives_iff.mp hw').2
        have h₂ := P.flankExposed v w hw hp a ha
        omega
      · exact hne (P.flankOwner v w hw hp a ha w' hw' (P.flankRecipient v w' hw' hp' a ha'))
  have hp := disjoint_triples_bound (P.exceptionalRecipients v) (C.neighbors v)
    triple inside size disjoint
  have hd := G.degreeEq v
  omega

theorem seven_packing (G : InteriorGraph C) (v : V) (hv : C.degree v = 7)
    (hdeep : C.contact v = 0) (nontrivial : ∀ x : InteriorNeighbor C v,
      P.next v (P.next v x) ≠ x) : (P.recipients v).card ≤ 4 := by
  classical
  let selected : Finset (InteriorNeighbor C v) :=
    Finset.univ.filter fun x => x.val ∈ P.recipients v
  have hcard : Fintype.card (InteriorNeighbor C v) = 7 := by
    change Fintype.card {w // w ∈ C.neighbors v} = 7
    rw [Fintype.card_coe]
    have := G.degreeEq v
    omega
  have hsep : ∀ x ∈ selected, P.next v x ∈ selected → P.next v (P.next v x) ∉ selected := by
    intro x hx hnext hnextnext
    obtain ⟨hx, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).2
    obtain ⟨hm, hpay⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hnext).2
    obtain ⟨hz, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hnextnext).2
    obtain ⟨hRight, hLeft⟩ := P.complete v (P.next v x) hm hpay
    rw [Equiv.symm_apply_apply] at hLeft
    have h := P.loneFive v (P.next v x).val hdeep hm hpay
      (P.next v (P.next v x)).val hRight x.val hLeft
      (mem_deepFives_iff.mp hz).1 (mem_deepFives_iff.mp hx).1
    exact nontrivial x (Subtype.ext h)
  have selectedBound := seven_recipients (P.next v) selected hcard hsep
  have hrec : P.recipients v ⊆ selected.image Subtype.val := by
    intro w hw
    refine Finset.mem_image.mpr ⟨⟨w, P.recipients_subset_neighbors v hw⟩, ?_, rfl⟩
    simp [selected, hw]
  exact ((Finset.card_le_card hrec).trans Finset.card_image_le).trans selectedBound

end PayerAllocation

end FiveMinus.Discharge
