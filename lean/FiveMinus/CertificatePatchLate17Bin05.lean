module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17LRRRChecked : bin 654853887248 patchLate17LRRRIn = (patchLate17LRRRLIn, patchLate17LRRRRIn) :=
  beq_iff_eq.mp (show (bin 654853887248 patchLate17LRRRIn == (patchLate17LRRRLIn, patchLate17LRRRRIn)) = true from by decide +kernel)

theorem patchLate17LRRChecked : bin 654840182809 patchLate17LRRIn = (patchLate17LRRLIn, patchLate17LRRRIn) :=
  beq_iff_eq.mp (show (bin 654840182809 patchLate17LRRIn == (patchLate17LRRLIn, patchLate17LRRRIn)) = true from by decide +kernel)

theorem patchLate17LRChecked : bin 654823686697 patchLate17LRIn = (patchLate17LRLIn, patchLate17LRRIn) :=
  beq_iff_eq.mp (show (bin 654823686697 patchLate17LRIn == (patchLate17LRLIn, patchLate17LRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
