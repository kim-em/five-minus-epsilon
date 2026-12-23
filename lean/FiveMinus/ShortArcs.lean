module

public import FiveMinus.Partitions
public import Mathlib.Tactic

@[expose] public section

/-! Shortening each consecutive block arc leaves three possible states at each
position of the shorter rim. The states recover the incoming and outgoing bits
of the original partition. -/

namespace FiveMinus.NoncrossingPartition

open scoped Classical

variable {k : ℕ}

/-- Consecutive positions in the linear rim order are in different blocks. -/
def ShortArcProper (p : NoncrossingPartition k) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → ¬ p.val.r i j

private theorem no_collision (p : NoncrossingPartition (k + 1))
    (hp : p.ShortArcProper) (i : Fin k)
    (ho : ∃ j, i.castSucc < j ∧ p.val.r i.castSucc j)
    (hc : ∃ j, j < i.succ ∧ p.val.r j i.succ) : False := by
  obtain ⟨b, hb, hib⟩ := ho
  obtain ⟨a, ha, haj⟩ := hc
  have hne := hp i.castSucc i.succ rfl
  have ha' : a < i.castSucc := by
    change a.val < i.val
    change a.val < i.val + 1 at ha
    by_contra! h
    have eq : a = i.castSucc := Fin.ext (by simp; omega)
    exact hne (eq ▸ haj)
  have hb' : i.succ < b := by
    change i.val + 1 < b.val
    change i.val < b.val at hb
    by_contra! h
    have eq : b = i.succ := Fin.ext (by simp; omega)
    exact hne (eq ▸ hib)
  have h := p.property ha' (show i.castSucc < i.succ from Nat.lt_succ_self _) hb' haj hib
  exact hne (p.val.iseqv.trans (p.val.iseqv.symm h) haj)

/-- Opening, closing, or unused at the position of the shortened arc. -/
noncomputable def shortArcCode (p : {p : NoncrossingPartition (k + 1) // p.ShortArcProper})
    (i : Fin k) : Fin 3 := by
  classical
  exact if ∃ j, i.castSucc < j ∧ p.val.val.r i.castSucc j then 1
    else if ∃ j, j < i.succ ∧ p.val.val.r j i.succ then 2 else 0

private theorem shortArcCode_eq_open (p : {p : NoncrossingPartition (k + 1) // p.ShortArcProper})
    (i : Fin k) :
    shortArcCode p i = 1 ↔ ∃ j, i.castSucc < j ∧ p.val.val.r i.castSucc j := by
  classical
  by_cases h : ∃ j, i.castSucc < j ∧ p.val.val.r i.castSucc j
  · simp [shortArcCode, h]
  · by_cases h' : ∃ j, j < i.succ ∧ p.val.val.r j i.succ <;> simp [shortArcCode, h, h']

private theorem shortArcCode_eq_close (p : {p : NoncrossingPartition (k + 1) // p.ShortArcProper})
    (i : Fin k) :
    shortArcCode p i = 2 ↔ ∃ j, j < i.succ ∧ p.val.val.r j i.succ := by
  classical
  by_cases h : ∃ j, j < i.succ ∧ p.val.val.r j i.succ
  · have h' : ¬ ∃ j, i.castSucc < j ∧ p.val.val.r i.castSucc j :=
      fun ho => no_collision p.val p.property i ho h
    simp [shortArcCode, h, h']
  · by_cases h' : ∃ j, i.castSucc < j ∧ p.val.val.r i.castSucc j <;>
      simp [shortArcCode, h, h']

theorem shortArcCode_injective : Function.Injective (shortArcCode (k := k)) := by
  classical
  intro p q h
  apply Subtype.ext
  apply code_injective
  funext i
  apply Prod.ext
  · simp only [code, decide_eq_decide]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact (shortArcCode_eq_close p j).symm.trans
        ((by rw [congrFun h j] : shortArcCode p j = 2 ↔ shortArcCode q j = 2).trans
          (shortArcCode_eq_close q j))
  · simp only [code, decide_eq_decide]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact iff_of_false (fun ⟨j, hj, _⟩ => (not_lt_of_ge (Fin.le_last j)) hj)
        (fun ⟨j, hj, _⟩ => (not_lt_of_ge (Fin.le_last j)) hj)
    · exact (shortArcCode_eq_open p j).symm.trans
        ((by rw [congrFun h j] : shortArcCode p j = 1 ↔ shortArcCode q j = 1).trans
          (shortArcCode_eq_open q j))

/-- Proper noncrossing partitions inject into ternary words of length `k - 1`. -/
theorem card_shortArcProper_le (k : ℕ) :
    Fintype.card {p : NoncrossingPartition k // p.ShortArcProper} ≤ 3 ^ (k - 1) := by
  classical
  cases k with
  | zero =>
    have h : Subsingleton {p : NoncrossingPartition 0 // p.ShortArcProper} :=
      ⟨fun p q => Subtype.ext (Subtype.ext (Setoid.ext fun i => Fin.elim0 i))⟩
    simpa using Fintype.card_le_one_iff_subsingleton.mpr h
  | succ k =>
    simpa [Fintype.card_fun] using
      Fintype.card_le_of_injective _ (shortArcCode_injective (k := k))

private theorem first_not_close
    (p : {p : NoncrossingPartition (k + 3) // p.ShortArcProper}) :
    shortArcCode p 0 ≠ 2 := by
  intro h
  obtain ⟨j, hj, hrel⟩ := (shortArcCode_eq_close p 0).mp h
  have eq : j = (0 : Fin (k + 2)).castSucc := by
    apply Fin.ext
    change j.val = 0
    change j.val < 1 at hj
    omega
  exact p.property _ _ rfl (eq ▸ hrel)

private theorem last_not_open
    (p : {p : NoncrossingPartition (k + 3) // p.ShortArcProper}) :
    shortArcCode p (Fin.last (k + 1)) ≠ 1 := by
  intro h
  obtain ⟨j, hj, hrel⟩ := (shortArcCode_eq_open p (Fin.last (k + 1))).mp h
  have eq : j = (Fin.last (k + 1)).succ := by
    apply Fin.ext
    change j.val = k + 1 + 1
    change k + 1 < j.val at hj
    have := j.isLt
    omega
  exact p.property _ _ rfl (eq ▸ hrel)

private noncomputable def shortArcCodeWithoutEnds
    (p : {p : NoncrossingPartition (k + 3) // p.ShortArcProper}) :
    Bool × (Fin k → Fin 3) × Bool :=
  (decide (shortArcCode p 0 = 1), fun j => shortArcCode p j.castSucc.succ,
    decide (shortArcCode p (Fin.last (k + 1)) = 2))

private theorem shortArcCodeWithoutEnds_injective :
    Function.Injective (shortArcCodeWithoutEnds (k := k)) := by
  intro p q h
  apply shortArcCode_injective
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hfirst : (shortArcCode p 0 = 1) ↔ (shortArcCode q 0 = 1) := by
      simpa only [shortArcCodeWithoutEnds, decide_eq_decide] using congrArg Prod.fst h
    have hp := first_not_close p
    have hq := first_not_close q
    generalize shortArcCode p 0 = a at hfirst hp ⊢
    generalize shortArcCode q 0 = b at hfirst hq ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · change shortArcCode p (Fin.last (k + 1)) = shortArcCode q (Fin.last (k + 1))
      have hlast : (shortArcCode p (Fin.last (k + 1)) = 2) ↔
          (shortArcCode q (Fin.last (k + 1)) = 2) := by
        simpa only [shortArcCodeWithoutEnds, decide_eq_decide] using
          congrArg (fun x => x.2.2) h
      have hp := last_not_open p
      have hq := last_not_open q
      generalize shortArcCode p (Fin.last (k + 1)) = a at hlast hp ⊢
      generalize shortArcCode q (Fin.last (k + 1)) = b at hlast hq ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    · exact congrFun (congrArg (fun x => x.2.1) h) l

/-- With at least three rim positions, each end has only two possible symbols. -/
theorem card_shortArcProper_le_of_three (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card {p : NoncrossingPartition k // p.ShortArcProper} ≤ 4 * 3 ^ (k - 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  simpa [Fintype.card_prod, Fintype.card_fun, ← mul_assoc,
    Nat.mul_comm (3 ^ j) 2] using
    Fintype.card_le_of_injective _ (shortArcCodeWithoutEnds_injective (k := j))

end FiveMinus.NoncrossingPartition
