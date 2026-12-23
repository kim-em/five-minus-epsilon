module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RRChecked : bin 659132004625 patchLate17RRIn = (patchLate17RRLIn, patchLate17RRRIn) :=
  beq_iff_eq.mp (show (bin 659132004625 patchLate17RRIn == (patchLate17RRLIn, patchLate17RRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
