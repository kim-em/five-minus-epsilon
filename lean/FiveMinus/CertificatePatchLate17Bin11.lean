module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RLChecked : bin 655143504008 patchLate17RLIn = (patchLate17RLLIn, patchLate17RLRIn) :=
  beq_iff_eq.mp (show (bin 655143504008 patchLate17RLIn == (patchLate17RLLIn, patchLate17RLRIn)) = true from by decide +kernel)

theorem patchLate17RRLLLLChecked : groupRows patchLate17RRLLLLIn = patchLate17RRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLLLLIn == patchLate17RRLLLLOut) = true from by decide +kernel)

theorem patchLate17RRLLLRChecked : groupRows patchLate17RRLLLRIn = patchLate17RRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLLLRIn == patchLate17RRLLLROut) = true from by decide +kernel)

theorem patchLate17RRLLLChecked : bin 657236181648 patchLate17RRLLLIn = (patchLate17RRLLLLIn, patchLate17RRLLLRIn) :=
  beq_iff_eq.mp (show (bin 657236181648 patchLate17RRLLLIn == (patchLate17RRLLLLIn, patchLate17RRLLLRIn)) = true from by decide +kernel)

theorem patchLate17RRLLRLChecked : groupRows patchLate17RRLLRLIn = patchLate17RRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLLRLIn == patchLate17RRLLRLOut) = true from by decide +kernel)

theorem patchLate17RRLLRRChecked : groupRows patchLate17RRLLRRIn = patchLate17RRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLLRRIn == patchLate17RRLLRROut) = true from by decide +kernel)

end FiveMinus.Certificate
