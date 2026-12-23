module

public import FiveMinus.CertificateResidualPacked
public import FiveMinus.CertificateResidualSoundness
public import FiveMinus.CertificateResidualBounds
public import FiveMinus.CertificatePackedIdentity

@[expose] public section

/-! Recover the verified equality coefficients after refinement evaluation. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option shiftLeft.threshold 4000000

theorem Batch.residualPrograms_pack (b : Batch) {width : ℕ} (hw : 0 < width) :
    (residualPrograms (b.matchTable width)).sum + residualEmpty * (b.units width : ℤ) =
      pack width b.length (fun i => residualAt (b.pattern width i)) := by
  rw [residualPrograms_eq]
  have hg (g : List ℕ) : (g.map ((b.matchTable width).codeResidual)).sum =
      pack width b.length (fun i => residualGroupAt (b.pattern width i) g) := by
    induction g with
    | nil => simp [residualGroupAt]
    | cons code g ih =>
      rw [List.map_cons, List.sum_cons, ih, b.codeResidual_eq _ hw, ← pack_add]
      rfl
  have hs (gs : List (List ℕ)) :
      (gs.map (fun r => (r.map (b.matchTable width).codeResidual).sum)).sum =
        pack width b.length (fun i => (gs.map (residualGroupAt (b.pattern width i))).sum) := by
    induction gs with
    | nil => simp
    | cons r gs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, hg, ← pack_add]
  have hu : (b.units width : ℤ) = pack width b.length (fun _ => 1) := by
    simp [Batch.units, laneMaskFast_eq hw, laneMask, packNat_cast]
  rw [hs, hu, ← pack_mul, ← pack_add]
  apply pack_congr
  intro i _
  simp [residualAt]

theorem packedResidualTotal_pack : packedResidualTotal =
    pack certificateWidth rimBatch.length (fun i => residualAt (rimBatch.pattern certificateWidth i)) :=
  packedResidualTotal_check.symm.trans (rimBatch.residualPrograms_pack (by decide))

theorem expectedResidual_verified : expectedResidual =
    pack certificateWidth rimBatch.length (fun i => residualAt (rimBatch.pattern certificateWidth i)) :=
  (show expectedResidual = packedResidualTotal by decide +kernel).trans packedResidualTotal_pack

end FiveMinus.Certificate
