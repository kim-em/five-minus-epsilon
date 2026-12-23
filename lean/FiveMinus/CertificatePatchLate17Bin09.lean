module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RLRRLLChecked : bin 655407723315 patchLate17RLRRLLIn = (patchLate17RLRRLLLIn, patchLate17RLRRLLRIn) :=
  beq_iff_eq.mp (show (bin 655407723315 patchLate17RLRRLLIn == (patchLate17RLRRLLLIn, patchLate17RLRRLLRIn)) = true from by decide +kernel)

theorem patchLate17RLRRLRLChecked : groupRows patchLate17RLRRLRLIn = patchLate17RLRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRLRLIn == patchLate17RLRRLRLOut) = true from by decide +kernel)

theorem patchLate17RLRRLRRChecked : groupRows patchLate17RLRRLRRIn = patchLate17RLRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRLRRIn == patchLate17RLRRLRROut) = true from by decide +kernel)

theorem patchLate17RLRRLRChecked : bin 655410629017 patchLate17RLRRLRIn = (patchLate17RLRRLRLIn, patchLate17RLRRLRRIn) :=
  beq_iff_eq.mp (show (bin 655410629017 patchLate17RLRRLRIn == (patchLate17RLRRLRLIn, patchLate17RLRRLRRIn)) = true from by decide +kernel)

theorem patchLate17RLRRLChecked : bin 655410608153 patchLate17RLRRLIn = (patchLate17RLRRLLIn, patchLate17RLRRLRIn) :=
  beq_iff_eq.mp (show (bin 655410608153 patchLate17RLRRLIn == (patchLate17RLRRLLIn, patchLate17RLRRLRIn)) = true from by decide +kernel)

theorem patchLate17RLRRRLLChecked : groupRows patchLate17RLRRRLLIn = patchLate17RLRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRRLLIn == patchLate17RLRRRLLOut) = true from by decide +kernel)

theorem patchLate17RLRRRLRChecked : groupRows patchLate17RLRRRLRIn = patchLate17RLRRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRRLRIn == patchLate17RLRRRLROut) = true from by decide +kernel)

theorem patchLate17RLRRRLChecked : bin 655411675673 patchLate17RLRRRLIn = (patchLate17RLRRRLLIn, patchLate17RLRRRLRIn) :=
  beq_iff_eq.mp (show (bin 655411675673 patchLate17RLRRRLIn == (patchLate17RLRRRLLIn, patchLate17RLRRRLRIn)) = true from by decide +kernel)

theorem patchLate17RLRRRRLChecked : groupRows patchLate17RLRRRRLIn = patchLate17RLRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRRRLIn == patchLate17RLRRRRLOut) = true from by decide +kernel)

theorem patchLate17RLRRRRRChecked : groupRows patchLate17RLRRRRRIn = patchLate17RLRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLRRRRRIn == patchLate17RLRRRRROut) = true from by decide +kernel)

theorem patchLate17RLRRRRChecked : bin 655412005008 patchLate17RLRRRRIn = (patchLate17RLRRRRLIn, patchLate17RLRRRRRIn) :=
  beq_iff_eq.mp (show (bin 655412005008 patchLate17RLRRRRIn == (patchLate17RLRRRRLIn, patchLate17RLRRRRRIn)) = true from by decide +kernel)

theorem patchLate17RLRRRChecked : bin 655411939344 patchLate17RLRRRIn = (patchLate17RLRRRLIn, patchLate17RLRRRRIn) :=
  beq_iff_eq.mp (show (bin 655411939344 patchLate17RLRRRIn == (patchLate17RLRRRLIn, patchLate17RLRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
