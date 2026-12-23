module

public import FiveMinus.CertificateCompiledSoundness
public import FiveMinus.CertificateWeightedPacked
public import FiveMinus.CertificateWeightedBounds
public import FiveMinus.CertificatePackedIdentity

@[expose] public section

/-! Recover the individual checked weighted evaluations from their packed sum. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option shiftLeft.threshold 4000000

theorem Batch.compiledTotal_pack (b : Batch) {width : ℕ} (hw : 0 < width) :
    compiledTotal (b.matchTable width) = pack width b.length (fun i => weightedAt (b.pattern width i)) := by
  rw [compiledTotal_eq]
  have h (gs : List (List ℕ)) :
      (gs.map (fun g => (g.map (fun c => (b.matchTable width).testValue (decodeTest c))).sum)).sum =
        pack width b.length (fun i => (gs.map (weightedGroupAt (b.pattern width i))).sum) := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      have hg : (g.map (fun c => (b.matchTable width).testValue (decodeTest c))).sum =
          b.testsValue width (g.map decodeTest) := by
        simp only [b.table_testValue, Batch.testsValue, List.map_map]
        rfl
      rw [hg, b.testsValue_eq _ hw, ← pack_add]
      apply pack_congr
      intro i _
      simp only [weightedGroupAt, List.map_map]
      rfl
  exact h flatCodeGroups

theorem packedWeightedTotal_pack : packedWeightedTotal =
    pack certificateWidth rimBatch.length (fun i => weightedAt (rimBatch.pattern certificateWidth i)) :=
  packedWeightedTotal_check.symm.trans (rimBatch.compiledTotal_pack (by decide))

theorem expectedWeighted_verified : expectedWeighted =
    pack certificateWidth rimBatch.length (fun i => weightedAt (rimBatch.pattern certificateWidth i)) :=
  (show expectedWeighted = packedWeightedTotal by decide +kernel).trans packedWeightedTotal_pack

end FiveMinus.Certificate
