module

public import FiveMinus.CertificatePatchTables

@[expose] public section

/-! One checked signed-expansion step. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchStage_step10 : edgeStep (4, 5) patchStage10 = patchStage11 :=
  beq_iff_eq.mp (show (edgeStep (4, 5) patchStage10 == patchStage11) = true from by decide +kernel)

end FiveMinus.Certificate
