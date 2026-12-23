module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step8 : edgeStep (3, 4) patchStage8 = patchStage9 :=
  beq_iff_eq.mp (show (edgeStep (3, 4) patchStage8 == patchStage9) = true from by decide +kernel)

end FiveMinus.Certificate
