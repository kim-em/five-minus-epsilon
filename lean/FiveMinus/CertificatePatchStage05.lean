module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step5 : edgeStep (2, 3) patchStage5 = patchStage6 :=
  beq_iff_eq.mp (show (edgeStep (2, 3) patchStage5 == patchStage6) = true from by decide +kernel)

end FiveMinus.Certificate
