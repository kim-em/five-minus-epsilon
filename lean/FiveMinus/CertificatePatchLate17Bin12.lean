module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RRLLRChecked : bin 657416884753 patchLate17RRLLRIn = (patchLate17RRLLRLIn, patchLate17RRLLRRIn) :=
  beq_iff_eq.mp (show (bin 657416884753 patchLate17RRLLRIn == (patchLate17RRLLRLIn, patchLate17RRLLRRIn)) = true from by decide +kernel)

theorem patchLate17RRLLChecked : bin 657240699408 patchLate17RRLLIn = (patchLate17RRLLLIn, patchLate17RRLLRIn) :=
  beq_iff_eq.mp (show (bin 657240699408 patchLate17RRLLIn == (patchLate17RRLLLIn, patchLate17RRLLRIn)) = true from by decide +kernel)

theorem patchLate17RRLRLLChecked : groupRows patchLate17RRLRLLIn = patchLate17RRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLRLLIn == patchLate17RRLRLLOut) = true from by decide +kernel)

theorem patchLate17RRLRLRChecked : groupRows patchLate17RRLRLRIn = patchLate17RRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLRLRIn == patchLate17RRLRLROut) = true from by decide +kernel)

theorem patchLate17RRLRLChecked : bin 659115230225 patchLate17RRLRLIn = (patchLate17RRLRLLIn, patchLate17RRLRLRIn) :=
  beq_iff_eq.mp (show (bin 659115230225 patchLate17RRLRLIn == (patchLate17RRLRLLIn, patchLate17RRLRLRIn)) = true from by decide +kernel)

theorem patchLate17RRLRRLChecked : groupRows patchLate17RRLRRLIn = patchLate17RRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLRRLIn == patchLate17RRLRRLOut) = true from by decide +kernel)

theorem patchLate17RRLRRRChecked : groupRows patchLate17RRLRRRIn = patchLate17RRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRLRRRIn == patchLate17RRLRRROut) = true from by decide +kernel)

theorem patchLate17RRLRRChecked : bin 659116603673 patchLate17RRLRRIn = (patchLate17RRLRRLIn, patchLate17RRLRRRIn) :=
  beq_iff_eq.mp (show (bin 659116603673 patchLate17RRLRRIn == (patchLate17RRLRRLIn, patchLate17RRLRRRIn)) = true from by decide +kernel)

theorem patchLate17RRLRChecked : bin 659116274329 patchLate17RRLRIn = (patchLate17RRLRLIn, patchLate17RRLRRIn) :=
  beq_iff_eq.mp (show (bin 659116274329 patchLate17RRLRIn == (patchLate17RRLRLIn, patchLate17RRLRRIn)) = true from by decide +kernel)

theorem patchLate17RRLChecked : bin 657559468305 patchLate17RRLIn = (patchLate17RRLLIn, patchLate17RRLRIn) :=
  beq_iff_eq.mp (show (bin 657559468305 patchLate17RRLIn == (patchLate17RRLLIn, patchLate17RRLRIn)) = true from by decide +kernel)

theorem patchLate17RRRLLLChecked : groupRows patchLate17RRRLLLIn = patchLate17RRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRLLLIn == patchLate17RRRLLLOut) = true from by decide +kernel)

theorem patchLate17RRRLLRChecked : groupRows patchLate17RRRLLRIn = patchLate17RRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRLLRIn == patchLate17RRRLLROut) = true from by decide +kernel)

end FiveMinus.Certificate
