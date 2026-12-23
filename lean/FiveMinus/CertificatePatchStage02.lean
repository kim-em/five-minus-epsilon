module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step2 : edgeStep (0, 9) patchStage2 = patchStage3 :=
  beq_iff_eq.mp (show (edgeStep (0, 9) patchStage2 == patchStage3) = true from by decide +kernel)

end FiveMinus.Certificate
