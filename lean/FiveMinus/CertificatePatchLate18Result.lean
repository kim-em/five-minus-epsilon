module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Identify the concatenation with the sorted coefficient table. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18Target : patchLate18Out = patchStage19 := rfl

end FiveMinus.Certificate
