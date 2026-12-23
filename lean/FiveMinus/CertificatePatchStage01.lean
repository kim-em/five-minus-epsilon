module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step1 : edgeStep (0, 1) patchStage1 = patchStage2 :=
  beq_iff_eq.mp (show (edgeStep (0, 1) patchStage1 == patchStage2) = true from by decide +kernel)

end FiveMinus.Certificate
