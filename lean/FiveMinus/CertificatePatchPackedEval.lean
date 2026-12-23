module

public import FiveMinus.CertificatePatchPacked
public import FiveMinus.CertificatePackedIdentity

@[expose] public section

/-! Recover the verified double-wheel evaluations from their packed sum. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option shiftLeft.threshold 4000000

theorem packedPatchTotal_pack : packedPatchTotal =
    pack certificateWidth rimBatch.length (fun i => evalRows (contactEval (rimBatch.pattern certificateWidth i)) patchRows) :=
  packedPatchTotal_check.symm.trans (rimBatch.patchValue_eq _ (by decide))

theorem expectedPatch_verified : expectedPatch =
    pack certificateWidth rimBatch.length (fun i => evalRows (contactEval (rimBatch.pattern certificateWidth i)) patchRows) :=
  (show expectedPatch = packedPatchTotal by decide +kernel).trans packedPatchTotal_pack

end FiveMinus.Certificate
