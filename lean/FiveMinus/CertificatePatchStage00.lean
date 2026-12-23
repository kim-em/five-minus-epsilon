module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step0 : edgeStep (8, 9) patchStage0 = patchStage1 :=
  beq_iff_eq.mp (show (edgeStep (8, 9) patchStage0 == patchStage1) = true from by decide +kernel)

end FiveMinus.Certificate
