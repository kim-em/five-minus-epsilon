module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RLLLLLChecked : groupRows patchLate17RLLLLLIn = patchLate17RLLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLLLLIn == patchLate17RLLLLLOut) = true from by decide +kernel)

theorem patchLate17RLLLLRChecked : groupRows patchLate17RLLLLRIn = patchLate17RLLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLLLRIn == patchLate17RLLLLROut) = true from by decide +kernel)

theorem patchLate17RLLLLChecked : bin 654870664473 patchLate17RLLLLIn = (patchLate17RLLLLLIn, patchLate17RLLLLRIn) :=
  beq_iff_eq.mp (show (bin 654870664473 patchLate17RLLLLIn == (patchLate17RLLLLLIn, patchLate17RLLLLRIn)) = true from by decide +kernel)

theorem patchLate17RLLLRLChecked : groupRows patchLate17RLLLRLIn = patchLate17RLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLLRLIn == patchLate17RLLLRLOut) = true from by decide +kernel)

theorem patchLate17RLLLRRChecked : groupRows patchLate17RLLLRRIn = patchLate17RLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLLRRIn == patchLate17RLLLRROut) = true from by decide +kernel)

theorem patchLate17RLLLRChecked : bin 654874784288 patchLate17RLLLRIn = (patchLate17RLLLRLIn, patchLate17RLLLRRIn) :=
  beq_iff_eq.mp (show (bin 654874784288 patchLate17RLLLRIn == (patchLate17RLLLRLIn, patchLate17RLLLRRIn)) = true from by decide +kernel)

theorem patchLate17RLLLChecked : bin 654873737353 patchLate17RLLLIn = (patchLate17RLLLLIn, patchLate17RLLLRIn) :=
  beq_iff_eq.mp (show (bin 654873737353 patchLate17RLLLIn == (patchLate17RLLLLIn, patchLate17RLLLRIn)) = true from by decide +kernel)

theorem patchLate17RLLRLLChecked : groupRows patchLate17RLLRLLIn = patchLate17RLLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLRLLIn == patchLate17RLLRLLOut) = true from by decide +kernel)

theorem patchLate17RLLRLRChecked : groupRows patchLate17RLLRLRIn = patchLate17RLLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLRLRIn == patchLate17RLLRLROut) = true from by decide +kernel)

theorem patchLate17RLLRLChecked : bin 655122248601 patchLate17RLLRLIn = (patchLate17RLLRLLIn, patchLate17RLLRLRIn) :=
  beq_iff_eq.mp (show (bin 655122248601 patchLate17RLLRLIn == (patchLate17RLLRLLIn, patchLate17RLLRLRIn)) = true from by decide +kernel)

theorem patchLate17RLLRRLChecked : groupRows patchLate17RLLRRLIn = patchLate17RLLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLRRLIn == patchLate17RLLRRLOut) = true from by decide +kernel)

theorem patchLate17RLLRRRChecked : groupRows patchLate17RLLRRRIn = patchLate17RLLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RLLRRRIn == patchLate17RLLRRROut) = true from by decide +kernel)

theorem patchLate17RLLRRChecked : bin 655125398057 patchLate17RLLRRIn = (patchLate17RLLRRLIn, patchLate17RLLRRRIn) :=
  beq_iff_eq.mp (show (bin 655125398057 patchLate17RLLRRIn == (patchLate17RLLRRLIn, patchLate17RLLRRRIn)) = true from by decide +kernel)

theorem patchLate17RLLRChecked : bin 655122323609 patchLate17RLLRIn = (patchLate17RLLRLIn, patchLate17RLLRRIn) :=
  beq_iff_eq.mp (show (bin 655122323609 patchLate17RLLRIn == (patchLate17RLLRLIn, patchLate17RLLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
