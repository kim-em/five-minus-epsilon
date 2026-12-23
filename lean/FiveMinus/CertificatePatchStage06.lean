module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step6 : edgeStep (2, 8) patchStage6 = patchStage7 :=
  beq_iff_eq.mp (show (edgeStep (2, 8) patchStage6 == patchStage7) = true from by decide +kernel)

end FiveMinus.Certificate
