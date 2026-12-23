module

public import FiveMinus.CertificateEnumeration
public import FiveMinus.CertificateResidualEval
public import FiveMinus.CertificateResidual
public import FiveMinus.Rim
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-! Check that each stored residual code defines a proper noncrossing rim partition. -/

namespace FiveMinus.Certificate

open Finset SimpleGraph
open scoped Classical

/-- Check the adjacent differences and the new equality arc at every position. -/
def residualCodeValid (code : ℕ) : Bool :=
  (List.range 14).all fun n => appendAllowed code n (getLane 4 code n)

def residualGroupValid (codes : List ℕ) : Bool := codes.all residualCodeValid

private theorem label_eq (code : ℕ) (i j : Rim) :
    getLane 4 code i.val = getLane 4 code j.val ↔ codePattern code i = codePattern code j := by
  change codeLabel code i = codeLabel code j ↔ _
  constructor
  · intro h
    funext b
    rw [← codeLabel_bit, ← codeLabel_bit, h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < 4
    · exact (codeLabel_bit code i ⟨b, hb⟩).trans ((congrFun h ⟨b, hb⟩).trans (codeLabel_bit code j ⟨b, hb⟩).symm)
    · have hpow : 16 ≤ 2 ^ b := Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)
      unfold codeLabel
      rw [Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by decide)).trans_le hpow),
        Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by decide)).trans_le hpow)]

private theorem latestOccurrence_none {code name n : ℕ} (hn : latestOccurrence code name n = none) :
    ∀ j < n, getLane 4 code j ≠ name := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have hne : getLane 4 code n ≠ name := fun h => by simp [latestOccurrence, h] at hn
    have hrec : latestOccurrence code name n = none := by simpa [latestOccurrence, hne] using hn
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih hrec j hj
    · exact hne

private theorem residualCode_noncrossing {code : ℕ} (h : residualCodeValid code = true) :
    ∀ a b c d : ℕ, a < b → b < c → c < d → d < 14 →
    getLane 4 code a = getLane 4 code c → getLane 4 code b = getLane 4 code d →
    getLane 4 code a = getLane 4 code b := by
  suffices ∀ d a b c : ℕ, a < b → b < c → c < d → d < 14 →
      getLane 4 code a = getLane 4 code c → getLane 4 code b = getLane 4 code d →
      getLane 4 code a = getLane 4 code b from fun _ _ _ _ => this _ _ _ _
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a b c hab hbc hcd hd hac hbd
    have hcheck := List.all_eq_true.mp h d (List.mem_range.mpr hd)
    simp only [appendAllowed, Bool.and_eq_true] at hcheck
    cases hh : latestOccurrence code (getLane 4 code d) d with
    | none => exact (latestOccurrence_none hh b (hbc.trans hcd) hbd).elim
    | some j =>
      obtain ⟨hjd, hname, hlast⟩ := latestOccurrence_some hh
      have hbj : b ≤ j := le_of_not_gt (fun hjb => hlast b hjb (hbc.trans hcd) hbd)
      rcases lt_trichotomy j c with hjc | rfl | hcj
      · have ha := List.all_eq_true.mp (by simpa only [hh] using hcheck.2) a
          (List.mem_range.mpr (hab.trans_le hbj))
        have hc := List.all_eq_true.mp ha c (by rw [List.mem_range'_1]; omega)
        simp [hac] at hc
      · exact hac.trans (hname.trans hbd.symm)
      · exact ih j hjd a b c hab hbc hcj (hjd.trans hd) hac (hbd.trans hname.symm)

private theorem residualCode_adjacent {code : ℕ} (h : residualCodeValid code = true) (i : Rim) :
    codePattern code i ≠ codePattern code (i + 1) := by
  apply (label_eq _ _ _).mpr.mt
  by_cases hi : i.val + 1 < 14
  · have hv : (i + 1).val = i.val + 1 := by
      simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hi]
    have hn := List.all_eq_true.mp h (i.val + 1) (List.mem_range.mpr hi)
    have hzero : i.val + 1 ≠ 0 := by omega
    simp only [appendAllowed, Bool.and_eq_true, beq_iff_eq, hzero, ite_false,
      Nat.add_sub_cancel, bne_iff_ne] at hn
    rw [hv]
    exact hn.1.1
  · have hv : i.val = 13 := by omega
    have hw : (i + 1).val = 0 := by simp [Fin.val_add, hv]
    have hn := List.all_eq_true.mp h 13 (List.mem_range.mpr (by decide : 13 < 14))
    simp only [appendAllowed, Bool.and_eq_true, beq_self_eq_true, ite_true, bne_iff_ne] at hn
    rw [hv, hw]
    exact Ne.symm hn.1.2

theorem residualCodeValid_sound {code : ℕ} (h : residualCodeValid code = true) :
    ∃ i : RimIndex (cycleGraph 14), Setoid.ker (codePattern code) = i.val.val := by
  refine ⟨⟨⟨Setoid.ker (codePattern code), ?_⟩, ?_⟩, rfl⟩
  · intro a b c d hab hbc hcd hac hbd
    exact (label_eq _ _ _).mp (residualCode_noncrossing h a.val b.val c.val d.val
      hab hbc hcd d.isLt ((label_eq _ _ _).mpr hac) ((label_eq _ _ _).mpr hbd))
  · intro a b hab he
    rcases cycleGraph_adj'.mp hab with hab | hab
    · have heq : a - b = 1 := Fin.ext (by simpa using hab)
      have ea : a = b + 1 := by rw [← heq, add_comm, sub_add_cancel]
      exact residualCode_adjacent h b (ea ▸ he.symm)
    · have heq : b - a = 1 := Fin.ext (by simpa using hab)
      have eb : b = a + 1 := by rw [← heq, add_comm, sub_add_cancel]
      exact residualCode_adjacent h a (eb ▸ he)

theorem residualGroups_valid_of_check
    (h : residualGroups.all residualGroupValid = true) :
    ∀ c ∈ residualGroups.flatten,
      ∃ i : RimIndex (cycleGraph 14), Setoid.ker (codePattern c) = i.val.val := by
  intro c hc
  obtain ⟨codes, hcodes, hc⟩ := List.mem_flatten.mp hc
  exact residualCodeValid_sound (List.all_eq_true.mp (List.all_eq_true.mp h codes hcodes) c hc)

end FiveMinus.Certificate
