module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RRRRRChecked : bin 659702755857 patchLate17RRRRRIn = (patchLate17RRRRRLIn, patchLate17RRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659702755857 patchLate17RRRRRIn == (patchLate17RRRRRLIn, patchLate17RRRRRRIn)) = true from by decide +kernel)

theorem patchLate17RRRRChecked : bin 659656618777 patchLate17RRRRIn = (patchLate17RRRRLIn, patchLate17RRRRRIn) :=
  beq_iff_eq.mp (show (bin 659656618777 patchLate17RRRRIn == (patchLate17RRRRLIn, patchLate17RRRRRIn)) = true from by decide +kernel)

theorem patchLate17RRRChecked : bin 659165885337 patchLate17RRRIn = (patchLate17RRRLIn, patchLate17RRRRIn) :=
  beq_iff_eq.mp (show (bin 659165885337 patchLate17RRRIn == (patchLate17RRRLIn, patchLate17RRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
