module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LRChecked : bin 654839137296 patchLate18LRIn = (patchLate18LRLIn, patchLate18LRRIn) :=
  beq_iff_eq.mp (show (bin 654839137296 patchLate18LRIn == (patchLate18LRLIn, patchLate18LRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
