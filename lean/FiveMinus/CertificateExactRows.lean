module

public import FiveMinus.CertificatePackedIdentity
public import FiveMinus.CertificateOrbit1
public import FiveMinus.CertificateOrbit2
public import FiveMinus.CertificateOrbit3

@[expose] public section

/-! Read the packed identity as separate integer identities on the certified rows. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option shiftLeft.threshold 4000000

/-- Unscaled double-wheel values in the numerical witness. -/
noncomputable def patchDigit (i : ℕ) : ℕ := getLane certificateWidth expectedPatch.toNat i

private noncomputable def patchSmallMask : ℕ :=
  laneMaskFast certificateWidth rimBatch.length * (2 ^ 11 - 1)

private theorem expectedPatch_nonneg : 0 ≤ expectedPatch := by decide +kernel

private theorem expectedPatch_fit :
    expectedPatch.toNat < 1 <<< (certificateWidth * rimBatch.length) := by
  set_option shiftLeft.threshold 4000000 in
  decide +kernel

private theorem expectedPatch_small : expectedPatch.toNat &&& patchSmallMask = expectedPatch.toNat := by
  set_option shiftLeft.threshold 4000000 in
  decide +kernel

theorem patchDigit_lt {i : ℕ} (hi : i < rimBatch.length) : patchDigit i < 2 ^ 11 := by
  unfold patchDigit
  have h : getLane certificateWidth patchSmallMask i = 2 ^ 11 - 1 := by
    rw [patchSmallMask, laneMaskFast_eq (by decide), laneMask, Nat.mul_comm, ← packNat_mul]
    simp only [mul_one]
    exact getLane_packNat (fun _ _ => by decide) hi
  have he := congrArg (fun x => getLane certificateWidth x i) expectedPatch_small
  rw [getLane_and, h] at he
  rw [← he]
  exact Nat.and_lt_two_pow _ (by decide)

theorem expectedPatch_pack : expectedPatch =
    pack certificateWidth rimBatch.length (fun i => (patchDigit i : ℤ)) := by
  have hfit : expectedPatch.toNat < 2 ^ (certificateWidth * rimBatch.length) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using expectedPatch_fit
  calc
    expectedPatch = (expectedPatch.toNat : ℤ) := (Int.toNat_of_nonneg expectedPatch_nonneg).symm
    _ = (packNat certificateWidth rimBatch.length patchDigit : ℤ) :=
      congrArg (fun n : ℕ => (n : ℤ)) (packNat_getLane (by decide) hfit).symm
    _ = _ := packNat_cast _

/-- The packed identity yields each row once the two input vectors have their
specified interpretations. The three image maps are already checked. -/
theorem rows_of_packed_witnesses {weighted residue : ℕ → ℤ}
    (hweighted : expectedWeighted = pack certificateWidth rimBatch.length weighted)
    (hresidue : expectedResidual = pack certificateWidth rimBatch.length residue)
    (hw : ∀ i < rimBatch.length, (weighted i).natAbs ≤ 2 ^ 58)
    (hr : ∀ i < rimBatch.length, (residue i).natAbs ≤ 2 ^ 40)
    {i : ℕ} (hi : i < rimBatch.length) :
    400000000000 * (patchDigit i : ℤ) = weighted i +
      weighted (laneSource certificateWidth 32768 orbitSwaps1 i) +
      weighted (laneSource certificateWidth 32768 orbitSwaps2 i) +
      weighted (laneSource certificateWidth 32768 orbitSwaps3 i) + residue i := by
  have hlo (i : ℕ) (hi : i < rimBatch.length) : -(rowOffset : ℤ) ≤ weighted i := by
    have h := hw i hi
    have := Int.le_natAbs (a := -(weighted i))
    have hnum : (2 ^ 58 : ℕ) ≤ rowOffset := by decide
    omega
  have hhi (i : ℕ) (hi : i < rimBatch.length) :
      weighted i + rowOffset < ((2 ^ certificateWidth : ℕ) : ℤ) := by
    have h := hw i hi
    have := Int.le_natAbs (a := weighted i)
    have hnum : ((2 ^ 58 : ℕ) : ℤ) + rowOffset < ((2 ^ certificateWidth : ℕ) : ℤ) := by decide
    omega
  have heq := packedWitness_identity
  let units := laneMaskFast certificateWidth rimBatch.length
  have hkeep1 : applyLaneSwaps certificateWidth 32768 orbitSwaps1 units = units := orbitSwaps1_units
  have hkeep2 : applyLaneSwaps certificateWidth 32768 orbitSwaps2 units = units := orbitSwaps2_units
  have hkeep3 : applyLaneSwaps certificateWidth 32768 orbitSwaps3 units = units := orbitSwaps3_units
  rw [expectedPatch_pack, hweighted, hresidue,
    permuteSigned_pack orbitSwaps1 (by decide) orbitSwaps1_valid hkeep1 hlo hhi,
    permuteSigned_pack orbitSwaps2 (by decide) orbitSwaps2_valid hkeep2 hlo hhi,
    permuteSigned_pack orbitSwaps3 (by decide) orbitSwaps3_valid hkeep3 hlo hhi,
    ← pack_mul, ← pack_add, ← pack_add, ← pack_add, ← pack_add] at heq
  apply pack_eq _ heq i hi
  intro j hj
  have hg1 := (rimBatch.laneSource_pattern orbitSwaps1 (rimPermutation 1) (by decide : 0 < certificateWidth)
    orbitSwaps1_valid orbitSwaps1_units orbitSwaps1_masks hj).1
  have hg2 := (rimBatch.laneSource_pattern orbitSwaps2 (rimPermutation 2) (by decide : 0 < certificateWidth)
    orbitSwaps2_valid orbitSwaps2_units orbitSwaps2_masks hj).1
  have hg3 := (rimBatch.laneSource_pattern orbitSwaps3 (rimPermutation 3) (by decide : 0 < certificateWidth)
    orbitSwaps3_valid orbitSwaps3_units orbitSwaps3_masks hj).1
  have w0 := hw j hj
  have w1 := hw _ hg1
  have w2 := hw _ hg2
  have w3 := hw _ hg3
  have r := hr j hj
  have hp := patchDigit_lt hj
  let a := weighted j
  let b := weighted (laneSource certificateWidth 32768 orbitSwaps1 j)
  let c := weighted (laneSource certificateWidth 32768 orbitSwaps2 j)
  let d := weighted (laneSource certificateWidth 32768 orbitSwaps3 j)
  let e := residue j
  let v := 400000000000 * (patchDigit j : ℤ)
  change (v - (a + b + c + d + e)).natAbs < 2 ^ certificateWidth
  have hp' : v.natAbs ≤ 400000000000 * (2 ^ 11 : ℕ) := by
    unfold v
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ hp.le
  have hd := Int.natAbs_sub_le v (a + b + c + d + e)
  have hab := Int.natAbs_add_le a b
  have habc := Int.natAbs_add_le (a + b) c
  have habcd := Int.natAbs_add_le (a + b + c) d
  have habcde := Int.natAbs_add_le (a + b + c + d) e
  have hn : 400000000000 * (2 ^ 11 : ℕ) + 4 * 2 ^ 58 + 2 ^ 40 < 2 ^ certificateWidth := by decide
  omega

end FiveMinus.Certificate
