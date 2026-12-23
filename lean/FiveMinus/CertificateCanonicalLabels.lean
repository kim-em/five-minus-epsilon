module

public import FiveMinus.Partitions
public import FiveMinus.CertificateRows
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Canonical names for proper noncrossing partitions of the fourteen rim positions. -/

namespace FiveMinus.Certificate

open Finset

/-- The first position carrying the name of a block. -/
noncomputable def firstInBlock (p : NoncrossingPartition 14) (i : Rim) : Rim := by
  classical
  exact (univ.filter (fun j => p.val.r j i)).min' ⟨i, mem_filter.mpr ⟨mem_univ _, p.val.iseqv.refl i⟩⟩

theorem firstInBlock_rel (p : NoncrossingPartition 14) (i : Rim) : p.val.r (firstInBlock p i) i := by
  classical
  have hm : firstInBlock p i ∈ univ.filter (fun j : Rim => p.val.r j i) := by
    unfold firstInBlock
    exact Finset.min'_mem _ _
  exact (mem_filter.mp hm).2

theorem firstInBlock_le (p : NoncrossingPartition 14) {i j : Rim} (hj : p.val.r j i) :
    firstInBlock p i ≤ j := by
  classical
  unfold firstInBlock
  exact Finset.min'_le _ j (mem_filter.mpr ⟨mem_univ _, hj⟩)

theorem firstInBlock_eq (p : NoncrossingPartition 14) (i j : Rim) :
    firstInBlock p i = firstInBlock p j ↔ p.val.r i j := by
  constructor
  · intro e
    exact p.val.iseqv.trans (p.val.iseqv.symm (firstInBlock_rel p i)) (e.symm ▸ firstInBlock_rel p j)
  · intro h
    apply le_antisymm
    · exact firstInBlock_le p (p.val.iseqv.trans (firstInBlock_rel p j) (p.val.iseqv.symm h))
    · exact firstInBlock_le p (p.val.iseqv.trans (firstInBlock_rel p i) h)

@[simp] theorem firstInBlock_idempotent (p : NoncrossingPartition 14) (i : Rim) :
    firstInBlock p (firstInBlock p i) = firstInBlock p i :=
  (firstInBlock_eq p _ _).mpr (firstInBlock_rel p i)

/-- The names introduced before a prefix cut. -/
noncomputable def namesBefore (p : NoncrossingPartition 14) (n : ℕ) : Finset Rim := by
  classical
  exact univ.filter (fun j => firstInBlock p j = j ∧ j.val < n)

/-- Number the blocks in order of first occurrence. -/
noncomputable def denseName (p : NoncrossingPartition 14) (i : Rim) : ℕ :=
  (namesBefore p (firstInBlock p i).val).card

theorem namesBefore_mono (p : NoncrossingPartition 14) {n m : ℕ} (h : n ≤ m) :
    namesBefore p n ⊆ namesBefore p m := by
  classical
  intro j hj
  rw [namesBefore, mem_filter] at hj ⊢
  exact ⟨mem_univ _, hj.2.1, hj.2.2.trans_le h⟩

theorem namesBefore_strict (p : NoncrossingPartition 14) {j : Rim} {n : ℕ}
    (hj : firstInBlock p j = j) (h : j.val < n) : (namesBefore p j.val).card < (namesBefore p n).card := by
  classical
  apply Finset.card_lt_card
  apply (namesBefore_mono p h.le).ssubset_of_ne
  intro e
  have hm : j ∈ namesBefore p n := by simp [namesBefore, hj, h]
  rw [← e] at hm
  simp [namesBefore] at hm

theorem denseName_eq (p : NoncrossingPartition 14) (i j : Rim) :
    denseName p i = denseName p j ↔ p.val.r i j := by
  rw [← firstInBlock_eq p i j]
  constructor
  · intro h
    rcases lt_trichotomy (firstInBlock p i).val (firstInBlock p j).val with hl | he | hr
    · exact ((namesBefore_strict p (firstInBlock_idempotent p i) hl).ne h).elim
    · exact Fin.ext he
    · exact ((namesBefore_strict p (firstInBlock_idempotent p j) hr).ne h.symm).elim
  · intro h
    simp [denseName, h]

theorem denseName_lt (p : NoncrossingPartition 14) (i : Rim) : denseName p i < 14 := by
  classical
  have hh : namesBefore p (firstInBlock p i).val ⊂ univ := by
    apply (subset_univ _).ssubset_of_ne
    intro e
    have h : firstInBlock p i ∈ namesBefore p (firstInBlock p i).val := by rw [e]; exact mem_univ _
    simp [namesBefore] at h
  simpa [denseName] using Finset.card_lt_card hh

theorem denseName_le_namesBefore (p : NoncrossingPartition 14) (i : Rim) :
    denseName p i ≤ (namesBefore p i.val).card := by
  apply Finset.card_le_card (namesBefore_mono p _)
  exact firstInBlock_le p (p.val.iseqv.refl i)

theorem denseName_lt_namesBefore (p : NoncrossingPartition 14) {i : Rim} (h : firstInBlock p i < i) :
    denseName p i < (namesBefore p i.val).card :=
  namesBefore_strict p (firstInBlock_idempotent p i) h

/-- A partition's canonical four-bit names record its equivalence relation exactly. -/
noncomputable def densePattern (p : NoncrossingPartition 14) : Pattern :=
  fun i bit => (denseName p i).testBit bit.val

theorem densePattern_eq (p : NoncrossingPartition 14) (i j : Rim) :
    densePattern p i = densePattern p j ↔ p.val.r i j := by
  rw [← denseName_eq p]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 4
    · exact congrFun h (⟨k, hk⟩ : Fin 4)
    · have hb : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((denseName_lt p i).trans_le ((by decide : 14 ≤ 16).trans hb)),
        Nat.testBit_lt_two_pow ((denseName_lt p j).trans_le ((by decide : 14 ≤ 16).trans hb))]
  · intro h
    funext b
    exact congrArg (Nat.testBit · b.val) h

/-- Reusing a name at its most recent occurrence passes the noncrossing insertion test. -/
theorem denseName_append (p : NoncrossingPartition 14) {h i : Rim}
    (heq : denseName p h = denseName p i)
    (hlast : ∀ j, h < j → j < i → denseName p j ≠ denseName p h)
    {a b : Rim} (ha : a < h) (hb : h < b) (hbi : b < i) :
    denseName p a ≠ denseName p b := by
  intro hab
  have hp := p.property ha hb hbi ((denseName_eq p _ _).mp hab) ((denseName_eq p _ _).mp heq)
  have hp' : denseName p a = denseName p h := (denseName_eq p _ _).mpr hp
  exact hlast b hb hbi (hab.symm.trans hp')

end FiveMinus.Certificate
