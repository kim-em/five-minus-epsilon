module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17LLLLLLChecked : groupRows patchLate17LLLLLLIn = patchLate17LLLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLLLLIn == patchLate17LLLLLLOut) = true from by decide +kernel)

theorem patchLate17LLLLLRChecked : groupRows patchLate17LLLLLRIn = patchLate17LLLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLLLRIn == patchLate17LLLLLROut) = true from by decide +kernel)

theorem patchLate17LLLLLChecked : bin 34360013328 patchLate17LLLLLIn = (patchLate17LLLLLLIn, patchLate17LLLLLRIn) :=
  beq_iff_eq.mp (show (bin 34360013328 patchLate17LLLLLIn == (patchLate17LLLLLLIn, patchLate17LLLLLRIn)) = true from by decide +kernel)

theorem patchLate17LLLLRLChecked : groupRows patchLate17LLLLRLIn = patchLate17LLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLLRLIn == patchLate17LLLLRLOut) = true from by decide +kernel)

theorem patchLate17LLLLRRChecked : groupRows patchLate17LLLLRRIn = patchLate17LLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLLRRIn == patchLate17LLLLRROut) = true from by decide +kernel)

theorem patchLate17LLLLRChecked : bin 103365756945 patchLate17LLLLRIn = (patchLate17LLLLRLIn, patchLate17LLLLRRIn) :=
  beq_iff_eq.mp (show (bin 103365756945 patchLate17LLLLRIn == (patchLate17LLLLRLIn, patchLate17LLLLRRIn)) = true from by decide +kernel)

theorem patchLate17LLLLChecked : bin 34365518592 patchLate17LLLLIn = (patchLate17LLLLLIn, patchLate17LLLLRIn) :=
  beq_iff_eq.mp (show (bin 34365518592 patchLate17LLLLIn == (patchLate17LLLLLIn, patchLate17LLLLRIn)) = true from by decide +kernel)

theorem patchLate17LLLRLLChecked : groupRows patchLate17LLLRLLIn = patchLate17LLLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLRLLIn == patchLate17LLLRLLOut) = true from by decide +kernel)

theorem patchLate17LLLRLRChecked : groupRows patchLate17LLLRLRIn = patchLate17LLLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLRLRIn == patchLate17LLLRLROut) = true from by decide +kernel)

theorem patchLate17LLLRLChecked : bin 311242802192 patchLate17LLLRLIn = (patchLate17LLLRLLIn, patchLate17LLLRLRIn) :=
  beq_iff_eq.mp (show (bin 311242802192 patchLate17LLLRLIn == (patchLate17LLLRLLIn, patchLate17LLLRLRIn)) = true from by decide +kernel)

theorem patchLate17LLLRRLChecked : groupRows patchLate17LLLRRLIn = patchLate17LLLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLRRLIn == patchLate17LLLRRLOut) = true from by decide +kernel)

theorem patchLate17LLLRRRChecked : groupRows patchLate17LLLRRRIn = patchLate17LLLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLLRRRIn == patchLate17LLLRRROut) = true from by decide +kernel)

theorem patchLate17LLLRRChecked : bin 586134620184 patchLate17LLLRRIn = (patchLate17LLLRRLIn, patchLate17LLLRRRIn) :=
  beq_iff_eq.mp (show (bin 586134620184 patchLate17LLLRRIn == (patchLate17LLLRRLIn, patchLate17LLLRRRIn)) = true from by decide +kernel)

theorem patchLate17LLLRChecked : bin 584255375376 patchLate17LLLRIn = (patchLate17LLLRLIn, patchLate17LLLRRIn) :=
  beq_iff_eq.mp (show (bin 584255375376 patchLate17LLLRIn == (patchLate17LLLRLIn, patchLate17LLLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
