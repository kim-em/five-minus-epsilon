module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step11 : edgeStep (4, 8) patchStage11 = patchStage12 :=
  beq_iff_eq.mp (show (edgeStep (4, 8) patchStage11 == patchStage12) = true from by decide +kernel)

end FiveMinus.Certificate
