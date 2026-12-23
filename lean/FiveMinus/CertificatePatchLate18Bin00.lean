module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LLLLLLLChecked : groupRows patchLate18LLLLLLLIn = patchLate18LLLLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLLLLIn == patchLate18LLLLLLLOut) = true from by decide +kernel)

theorem patchLate18LLLLLLRChecked : groupRows patchLate18LLLLLLRIn = patchLate18LLLLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLLLRIn == patchLate18LLLLLLROut) = true from by decide +kernel)

theorem patchLate18LLLLLLChecked : bin 5522496 patchLate18LLLLLLIn = (patchLate18LLLLLLLIn, patchLate18LLLLLLRIn) :=
  beq_iff_eq.mp (show (bin 5522496 patchLate18LLLLLLIn == (patchLate18LLLLLLLIn, patchLate18LLLLLLRIn)) = true from by decide +kernel)

theorem patchLate18LLLLLRLChecked : groupRows patchLate18LLLLLRLIn = patchLate18LLLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLLRLIn == patchLate18LLLLLRLOut) = true from by decide +kernel)

theorem patchLate18LLLLLRRChecked : groupRows patchLate18LLLLLRRIn = patchLate18LLLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLLRRIn == patchLate18LLLLLRROut) = true from by decide +kernel)

theorem patchLate18LLLLLRChecked : bin 34365278224 patchLate18LLLLLRIn = (patchLate18LLLLLRLIn, patchLate18LLLLLRRIn) :=
  beq_iff_eq.mp (show (bin 34365278224 patchLate18LLLLLRIn == (patchLate18LLLLLRLIn, patchLate18LLLLLRRIn)) = true from by decide +kernel)

theorem patchLate18LLLLLChecked : bin 34360017920 patchLate18LLLLLIn = (patchLate18LLLLLLIn, patchLate18LLLLLRIn) :=
  beq_iff_eq.mp (show (bin 34360017920 patchLate18LLLLLIn == (patchLate18LLLLLLIn, patchLate18LLLLLRIn)) = true from by decide +kernel)

theorem patchLate18LLLLRLLChecked : groupRows patchLate18LLLLRLLIn = patchLate18LLLLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLRLLIn == patchLate18LLLLRLLOut) = true from by decide +kernel)

theorem patchLate18LLLLRLRChecked : groupRows patchLate18LLLLRLRIn = patchLate18LLLLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLRLRIn == patchLate18LLLLRLROut) = true from by decide +kernel)

theorem patchLate18LLLLRLChecked : bin 73305179153 patchLate18LLLLRLIn = (patchLate18LLLLRLLIn, patchLate18LLLLRLRIn) :=
  beq_iff_eq.mp (show (bin 73305179153 patchLate18LLLLRLIn == (patchLate18LLLLRLLIn, patchLate18LLLLRLRIn)) = true from by decide +kernel)

theorem patchLate18LLLLRRLChecked : groupRows patchLate18LLLLRRLIn = patchLate18LLLLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLRRLIn == patchLate18LLLLRRLOut) = true from by decide +kernel)

theorem patchLate18LLLLRRRChecked : groupRows patchLate18LLLLRRRIn = patchLate18LLLLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLLRRRIn == patchLate18LLLLRRROut) = true from by decide +kernel)

theorem patchLate18LLLLRRChecked : bin 241379324723 patchLate18LLLLRRIn = (patchLate18LLLLRRLIn, patchLate18LLLLRRRIn) :=
  beq_iff_eq.mp (show (bin 241379324723 patchLate18LLLLRRIn == (patchLate18LLLLRRLIn, patchLate18LLLLRRRIn)) = true from by decide +kernel)

theorem patchLate18LLLLRChecked : bin 103370209297 patchLate18LLLLRIn = (patchLate18LLLLRLIn, patchLate18LLLLRRIn) :=
  beq_iff_eq.mp (show (bin 103370209297 patchLate18LLLLRIn == (patchLate18LLLLRLIn, patchLate18LLLLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
