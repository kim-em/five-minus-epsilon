module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Identify the concatenation with the sorted coefficient table. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17Target : patchLate17Out = patchStage18 := rfl

end FiveMinus.Certificate
