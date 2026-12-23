module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step9 : edgeStep (3, 8) patchStage9 = patchStage10 :=
  beq_iff_eq.mp (show (edgeStep (3, 8) patchStage9 == patchStage10) = true from by decide +kernel)

end FiveMinus.Certificate
