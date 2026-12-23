module

public import FiveMinus.CertificatePatchTables
public import FiveMinus.CertificatePatchValues

@[expose] public section

/-! Bounds for the exact packed patch values before multiplication by the scale. -/

namespace FiveMinus.Certificate

theorem componentFactor_natAbs (p : Pattern) (mask : ℕ) : (componentFactor p mask).natAbs ≤ 9 := by
  change (5 - (contactNames p mask : ℤ)).natAbs ≤ 9
  have := contactNames_le p mask
  omega

theorem contactEval_natAbs (p : Pattern) (code : ℕ) : (contactEval p code).natAbs ≤ 9 ^ 10 := by
  have h (ms : List ℕ) : ((ms.map (componentFactor p)).prod).natAbs ≤ 9 ^ ms.length := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, List.length_cons, pow_succ]
      rw [Nat.mul_comm (9 ^ ms.length)]
      exact Nat.mul_le_mul (componentFactor_natAbs p m) ih
  exact (h (contactList code)).trans (Nat.pow_le_pow_right (by decide) (contactList_length code))

private def patchMass (xs : List Row) : ℕ := (xs.map (fun x => x.2.natAbs)).sum

private theorem patchMass_check : patchMass patchRows = 29274 := by
  decide +kernel

theorem patchAt_bound (p : Pattern) : (evalRows (contactEval p) patchRows).natAbs ≤ 29274 * 9 ^ 10 := by
  have h (xs : List Row) : (evalRows (contactEval p) xs).natAbs ≤ patchMass xs * 9 ^ 10 := by
    induction xs with
    | nil => simp [evalRows, patchMass]
    | cons x xs ih =>
      simp only [evalRows, patchMass, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
        (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (contactEval_natAbs p _)) ih)
  simpa only [patchMass_check] using h patchRows

end FiveMinus.Certificate
