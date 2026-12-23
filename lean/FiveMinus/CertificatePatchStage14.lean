module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step14 : edgeStep (6, 7) patchStage14 = patchStage15 :=
  beq_iff_eq.mp (show (edgeStep (6, 7) patchStage14 == patchStage15) = true from by decide +kernel)

end FiveMinus.Certificate
