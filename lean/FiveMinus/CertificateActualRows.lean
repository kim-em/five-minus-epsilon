module

public import FiveMinus.CertificateExactRows
public import FiveMinus.CertificatePatchBounds
public import FiveMinus.CertificateWeightedBounds
public import FiveMinus.CertificateResidualBounds

@[expose] public section

/-! Read the checked packed identity in the certificate's partition semantics. -/

namespace FiveMinus.Certificate

/-- Evaluate the weighted tests on the four images, in the supplied order. -/
def actualWeightedOrbit (p : Pattern) : ℤ :=
  weightedAt p + weightedAt (p ∘ rimPermutation 1) +
    weightedAt (p ∘ rimPermutation 2) + weightedAt (p ∘ rimPermutation 3)

private theorem weightedAt_natAbs_bound (p : Pattern) : (weightedAt p).natAbs ≤ 2 ^ 58 := by
  have h := weightedAt_bounds p
  have hm : (33069991574381139 : ℕ) ≤ 2 ^ 58 := by decide
  omega

/-- The mathematical row identity follows from the three evaluation checks. -/
theorem actualRows_of_packed
    (hpatch : expectedPatch = pack certificateWidth rimBatch.length
      (fun j => evalRows (contactEval (rimBatch.pattern certificateWidth j)) patchRows))
    (hweighted : expectedWeighted = pack certificateWidth rimBatch.length
      (fun j => weightedAt (rimBatch.pattern certificateWidth j)))
    (hresidual : expectedResidual = pack certificateWidth rimBatch.length
      (fun j => residualAt (rimBatch.pattern certificateWidth j)))
    {i : ℕ} (hi : i < rimBatch.length) :
    400000000000 * evalRows (contactEval (rimBatch.pattern certificateWidth i)) patchRows =
      actualWeightedOrbit (rimBatch.pattern certificateWidth i) + residualAt (rimBatch.pattern certificateWidth i) := by
  have hp : (patchDigit i : ℤ) = evalRows (contactEval (rimBatch.pattern certificateWidth i)) patchRows := by
    apply pack_eq _ (expectedPatch_pack.symm.trans hpatch) i hi
    intro j hj
    have hsmall := patchDigit_lt hj
    have hbound := patchAt_bound (rimBatch.pattern certificateWidth j)
    have hab := Int.natAbs_sub_le (patchDigit j : ℤ) (evalRows (contactEval (rimBatch.pattern certificateWidth j)) patchRows)
    rw [Int.natAbs_natCast] at hab
    have hnum : (2 ^ 11 : ℕ) + 29274 * 9 ^ 10 < 2 ^ certificateWidth := by decide
    omega
  have h := rows_of_packed_witnesses hweighted hresidual (fun j _ => weightedAt_natAbs_bound _)
    (fun j _ => (residualAt_bound _).trans (by decide)) hi
  have h1 := rimBatch.laneSource_pattern orbitSwaps1 (rimPermutation 1) (by decide : 0 < certificateWidth)
    orbitSwaps1_valid orbitSwaps1_units orbitSwaps1_masks hi
  have h2 := rimBatch.laneSource_pattern orbitSwaps2 (rimPermutation 2) (by decide : 0 < certificateWidth)
    orbitSwaps2_valid orbitSwaps2_units orbitSwaps2_masks hi
  have h3 := rimBatch.laneSource_pattern orbitSwaps3 (rimPermutation 3) (by decide : 0 < certificateWidth)
    orbitSwaps3_valid orbitSwaps3_units orbitSwaps3_masks hi
  have congrWeight (p q : Pattern) (hpq : SamePattern p q) : weightedAt p = weightedAt q := by
    have hgroup : weightedGroupAt p = weightedGroupAt q := by
      funext g
      unfold weightedGroupAt
      apply congrArg List.sum
      exact List.map_congr_left (fun c _ => hpq.test_eval (decodeTest c))
    simp only [weightedAt, hgroup]
  rw [hp, ← congrWeight _ _ h1.2, ← congrWeight _ _ h2.2, ← congrWeight _ _ h3.2] at h
  exact h

end FiveMinus.Certificate
