module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LRChecked : bin 611385090632478727 patchLate19LRIn = (patchLate19LRLIn, patchLate19LRRIn) :=
  beq_iff_eq.mp (show (bin 611385090632478727 patchLate19LRIn == (patchLate19LRLIn, patchLate19LRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
