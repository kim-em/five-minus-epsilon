module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step4 : edgeStep (1, 9) patchStage4 = patchStage5 :=
  beq_iff_eq.mp (show (edgeStep (1, 9) patchStage4 == patchStage5) = true from by decide +kernel)

end FiveMinus.Certificate
