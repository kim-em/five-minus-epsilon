module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LLRChecked : bin 652974764944 patchLate18LLRIn = (patchLate18LLRLIn, patchLate18LLRRIn) :=
  beq_iff_eq.mp (show (bin 652974764944 patchLate18LLRIn == (patchLate18LLRLIn, patchLate18LLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
