module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RLRRChecked : bin 655411655184 patchLate17RLRRIn = (patchLate17RLRRLIn, patchLate17RLRRRIn) :=
  beq_iff_eq.mp (show (bin 655411655184 patchLate17RLRRIn == (patchLate17RLRRLIn, patchLate17RLRRRIn)) = true from by decide +kernel)

theorem patchLate17RLRChecked : bin 655407534745 patchLate17RLRIn = (patchLate17RLRLIn, patchLate17RLRRIn) :=
  beq_iff_eq.mp (show (bin 655407534745 patchLate17RLRIn == (patchLate17RLRLIn, patchLate17RLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
