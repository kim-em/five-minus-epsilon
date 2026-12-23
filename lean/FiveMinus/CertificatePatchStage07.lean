module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step7 : edgeStep (2, 9) patchStage7 = patchStage8 :=
  beq_iff_eq.mp (show (edgeStep (2, 9) patchStage7 == patchStage8) = true from by decide +kernel)

end FiveMinus.Certificate
