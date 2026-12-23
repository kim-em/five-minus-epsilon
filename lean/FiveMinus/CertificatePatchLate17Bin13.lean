module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RRRLLChecked : bin 659132355225 patchLate17RRRLLIn = (patchLate17RRRLLLIn, patchLate17RRRLLRIn) :=
  beq_iff_eq.mp (show (bin 659132355225 patchLate17RRRLLIn == (patchLate17RRRLLLIn, patchLate17RRRLLRIn)) = true from by decide +kernel)

theorem patchLate17RRRLRLChecked : groupRows patchLate17RRRLRLIn = patchLate17RRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRLRLIn == patchLate17RRRLRLOut) = true from by decide +kernel)

theorem patchLate17RRRLRRChecked : groupRows patchLate17RRRLRRIn = patchLate17RRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRLRRIn == patchLate17RRRLRROut) = true from by decide +kernel)

theorem patchLate17RRRLRChecked : bin 659165557280 patchLate17RRRLRIn = (patchLate17RRRLRLIn, patchLate17RRRLRRIn) :=
  beq_iff_eq.mp (show (bin 659165557280 patchLate17RRRLRIn == (patchLate17RRRLRLIn, patchLate17RRRLRRIn)) = true from by decide +kernel)

theorem patchLate17RRRLChecked : bin 659134427689 patchLate17RRRLIn = (patchLate17RRRLLIn, patchLate17RRRLRIn) :=
  beq_iff_eq.mp (show (bin 659134427689 patchLate17RRRLIn == (patchLate17RRRLLIn, patchLate17RRRLRIn)) = true from by decide +kernel)

theorem patchLate17RRRRLLChecked : groupRows patchLate17RRRRLLIn = patchLate17RRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRRLLIn == patchLate17RRRRLLOut) = true from by decide +kernel)

theorem patchLate17RRRRLRChecked : groupRows patchLate17RRRRLRIn = patchLate17RRRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRRLRIn == patchLate17RRRRLROut) = true from by decide +kernel)

theorem patchLate17RRRRLChecked : bin 659652101273 patchLate17RRRRLIn = (patchLate17RRRRLLIn, patchLate17RRRRLRIn) :=
  beq_iff_eq.mp (show (bin 659652101273 patchLate17RRRRLIn == (patchLate17RRRRLLIn, patchLate17RRRRLRIn)) = true from by decide +kernel)

theorem patchLate17RRRRRLLChecked : groupRows patchLate17RRRRRLLIn = patchLate17RRRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRRRLLIn == patchLate17RRRRRLLOut) = true from by decide +kernel)

theorem patchLate17RRRRRLRChecked : groupRows patchLate17RRRRRLRIn = patchLate17RRRRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRRRLRIn == patchLate17RRRRRLROut) = true from by decide +kernel)

theorem patchLate17RRRRRLChecked : bin 659702454544 patchLate17RRRRRLIn = (patchLate17RRRRRLLIn, patchLate17RRRRRLRIn) :=
  beq_iff_eq.mp (show (bin 659702454544 patchLate17RRRRRLIn == (patchLate17RRRRRLLIn, patchLate17RRRRRLRIn)) = true from by decide +kernel)

theorem patchLate17RRRRRRLChecked : groupRows patchLate17RRRRRRLIn = patchLate17RRRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRRRRLIn == patchLate17RRRRRRLOut) = true from by decide +kernel)

theorem patchLate17RRRRRRRLChecked : groupRows patchLate17RRRRRRRLIn = patchLate17RRRRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRRRRRLIn == patchLate17RRRRRRRLOut) = true from by decide +kernel)

theorem patchLate17RRRRRRRRChecked : groupRows patchLate17RRRRRRRRIn = patchLate17RRRRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17RRRRRRRRIn == patchLate17RRRRRRRROut) = true from by decide +kernel)

theorem patchLate17RRRRRRRChecked : bin 659706950176 patchLate17RRRRRRRIn = (patchLate17RRRRRRRLIn, patchLate17RRRRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659706950176 patchLate17RRRRRRRIn == (patchLate17RRRRRRRLIn, patchLate17RRRRRRRRIn)) = true from by decide +kernel)

theorem patchLate17RRRRRRChecked : bin 659706626713 patchLate17RRRRRRIn = (patchLate17RRRRRRLIn, patchLate17RRRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659706626713 patchLate17RRRRRRIn == (patchLate17RRRRRRLIn, patchLate17RRRRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
