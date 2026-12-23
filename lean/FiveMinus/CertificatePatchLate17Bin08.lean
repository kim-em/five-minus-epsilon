module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RLLChecked : bin 654875068552 patchLate17RLLIn = (patchLate17RLLLIn, patchLate17RLLRIn) :=
  beq_iff_eq.mp (show (bin 654875068552 patchLate17RLLIn == (patchLate17RLLLIn, patchLate17RLLRIn)) = true from by decide +kernel)

theorem patchLate17RLRLLLChecked : groupRows patchLate17RLRLLLIn = patchLate17RLRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRLLLIn == patchLate17RLRLLLOut) = true from by decide +kernel)

theorem patchLate17RLRLLRChecked : groupRows patchLate17RLRLLRIn = patchLate17RLRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRLLRIn == patchLate17RLRLLROut) = true from by decide +kernel)

theorem patchLate17RLRLLChecked : bin 655358308889 patchLate17RLRLLIn = (patchLate17RLRLLLIn, patchLate17RLRLLRIn) :=
  beq_iff_eq.mp (show (bin 655358308889 patchLate17RLRLLIn == (patchLate17RLRLLLIn, patchLate17RLRLLRIn)) = true from by decide +kernel)

theorem patchLate17RLRLRLChecked : groupRows patchLate17RLRLRLIn = patchLate17RLRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRLRLIn == patchLate17RLRLRLOut) = true from by decide +kernel)

theorem patchLate17RLRLRRLChecked : groupRows patchLate17RLRLRRLIn = patchLate17RLRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRLRRLIn == patchLate17RLRLRRLOut) = true from by decide +kernel)

theorem patchLate17RLRLRRRChecked : groupRows patchLate17RLRLRRRIn = patchLate17RLRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRLRRRIn == patchLate17RLRLRRROut) = true from by decide +kernel)

theorem patchLate17RLRLRRChecked : bin 655407481361 patchLate17RLRLRRIn = (patchLate17RLRLRRLIn, patchLate17RLRLRRRIn) :=
  beq_iff_eq.mp (show (bin 655407481361 patchLate17RLRLRRIn == (patchLate17RLRLRRLIn, patchLate17RLRLRRRIn)) = true from by decide +kernel)

theorem patchLate17RLRLRChecked : bin 655394117913 patchLate17RLRLRIn = (patchLate17RLRLRLIn, patchLate17RLRLRRIn) :=
  beq_iff_eq.mp (show (bin 655394117913 patchLate17RLRLRIn == (patchLate17RLRLRLIn, patchLate17RLRLRRIn)) = true from by decide +kernel)

theorem patchLate17RLRLChecked : bin 655390688329 patchLate17RLRLIn = (patchLate17RLRLLIn, patchLate17RLRLRIn) :=
  beq_iff_eq.mp (show (bin 655390688329 patchLate17RLRLIn == (patchLate17RLRLLIn, patchLate17RLRLRIn)) = true from by decide +kernel)

theorem patchLate17RLRRLLLChecked : groupRows patchLate17RLRRLLLIn = patchLate17RLRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRLLLIn == patchLate17RLRRLLLOut) = true from by decide +kernel)

theorem patchLate17RLRRLLRChecked : groupRows patchLate17RLRRLLRIn = patchLate17RLRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRLLRIn == patchLate17RLRRLLROut) = true from by decide +kernel)

end FiveMinus.Certificate
