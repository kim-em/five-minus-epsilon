module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LRRRRChecked : bin 654873739920 patchLate18LRRRRIn = (patchLate18LRRRRLIn, patchLate18LRRRRRIn) :=
  beq_iff_eq.mp (show (bin 654873739920 patchLate18LRRRRIn == (patchLate18LRRRRLIn, patchLate18LRRRRRIn)) = true from by decide +kernel)

theorem patchLate18LRRRChecked : bin 654870664473 patchLate18LRRRIn = (patchLate18LRRRLIn, patchLate18LRRRRIn) :=
  beq_iff_eq.mp (show (bin 654870664473 patchLate18LRRRIn == (patchLate18LRRRLIn, patchLate18LRRRRIn)) = true from by decide +kernel)

theorem patchLate18LRRChecked : bin 654854097177 patchLate18LRRIn = (patchLate18LRRLIn, patchLate18LRRRIn) :=
  beq_iff_eq.mp (show (bin 654854097177 patchLate18LRRIn == (patchLate18LRRLIn, patchLate18LRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
