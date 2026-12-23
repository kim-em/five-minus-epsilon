module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step13 : edgeStep (5, 8) patchStage13 = patchStage14 :=
  beq_iff_eq.mp (show (edgeStep (5, 8) patchStage13 == patchStage14) = true from by decide +kernel)

end FiveMinus.Certificate
