module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step16 : edgeStep (6, 9) patchStage16 = patchStage17 :=
  beq_iff_eq.mp (show (edgeStep (6, 9) patchStage16 == patchStage17) = true from by decide +kernel)

end FiveMinus.Certificate
