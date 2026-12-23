module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step3 : edgeStep (1, 2) patchStage3 = patchStage4 :=
  beq_iff_eq.mp (show (edgeStep (1, 2) patchStage3 == patchStage4) = true from by decide +kernel)

end FiveMinus.Certificate
