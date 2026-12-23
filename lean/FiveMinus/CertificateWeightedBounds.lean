module

public import FiveMinus.CertificateWeightMass
public import FiveMinus.CertificatePatchValues

@[expose] public section

/-! Bounds for decoding signed packed values of the supplied weighted tests. -/

namespace FiveMinus.Certificate

/-- Test evaluations lie between nine times the weight in each direction. -/
theorem Test.eval_bounds (p : Pattern) (t : Test) (hs : t.spokes.length ≤ 14) :
    -9 * (t.weight : ℤ) ≤ t.eval p ∧ t.eval p ≤ 9 * (t.weight : ℤ) := by
  have hw : 0 ≤ (t.weight : ℤ) := Int.natCast_nonneg _
  unfold eval
  split
  · let f : ℤ := if t.spokes.isEmpty then 1 else 5 - (distinctNames p t.spokes : ℤ)
    change -9 * (t.weight : ℤ) ≤ (t.weight : ℤ) * f ∧ (t.weight : ℤ) * f ≤ 9 * (t.weight : ℤ)
    have hcount : (distinctNames p t.spokes : ℤ) ≤ 14 := by
      exact_mod_cast (distinctNames_le_length p t.spokes).trans hs
    have hnonneg := Int.natCast_nonneg (distinctNames p t.spokes)
    have hb : -9 ≤ f ∧ f ≤ 9 := by
      dsimp [f]
      split <;> omega
    constructor
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb.1 hw
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb.2 hw
  · omega

private theorem decodedSpokes_length (code : ℕ) : (decodeTest code).spokes.length ≤ 14 := by
  calc
    (decodeTest code).spokes.length ≤ (List.finRange 14).length := List.length_filter_le _ _
    _ = 14 := List.length_finRange

/-- Sum the observations from a group of encoded tests. -/
def weightedGroupAt (p : Pattern) (ts : List ℕ) : ℤ :=
  (ts.map (fun c => (decodeTest c).eval p)).sum

theorem weightedGroupAt_bounds (p : Pattern) (ts : List ℕ) :
    -9 * (codeWeightMass ts : ℤ) ≤ weightedGroupAt p ts ∧ weightedGroupAt p ts ≤ 9 * (codeWeightMass ts : ℤ) := by
  induction ts with
  | nil => simp [weightedGroupAt, codeWeightMass]
  | cons c ts ih =>
    have h := (decodeTest c).eval_bounds p (decodedSpokes_length c)
    change -9 * ((c % 2 ^ 52 : ℕ) : ℤ) ≤ (decodeTest c).eval p ∧
      (decodeTest c).eval p ≤ 9 * ((c % 2 ^ 52 : ℕ) : ℤ) at h
    simp only [weightedGroupAt, codeWeightMass, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    omega

def weightedAt (p : Pattern) : ℤ := (flatCodeGroups.map (weightedGroupAt p)).sum

theorem weightedAt_bounds (p : Pattern) :
    -33069991574381139 ≤ weightedAt p ∧ weightedAt p ≤ 33069991574381139 := by
  have h (gs : List (List ℕ)) :
      -9 * ((gs.map codeWeightMass).sum : ℤ) ≤ (gs.map (weightedGroupAt p)).sum ∧
      (gs.map (weightedGroupAt p)).sum ≤ 9 * ((gs.map codeWeightMass).sum : ℤ) := by
    induction gs with
    | nil => simp
    | cons r gs ih =>
      have hr := weightedGroupAt_bounds p r
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      omega
  have hr := h flatCodeGroups
  rw [totalWeightMass, show -9 * ((3674443508264571 : ℕ) : ℤ) = -33069991574381139 by decide,
    show 9 * ((3674443508264571 : ℕ) : ℤ) = 33069991574381139 by decide] at hr
  exact hr

end FiveMinus.Certificate
