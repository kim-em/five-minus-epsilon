module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LRLLRLChecked : groupRows patchLate18LRLLRLIn = patchLate18LRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLLRLIn == patchLate18LRLLRLOut) = true from by decide +kernel)

theorem patchLate18LRLLRRChecked : groupRows patchLate18LRLLRRIn = patchLate18LRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLLRRIn == patchLate18LRLLRROut) = true from by decide +kernel)

theorem patchLate18LRLLRChecked : bin 654820520473 patchLate18LRLLRIn = (patchLate18LRLLRLIn, patchLate18LRLLRRIn) :=
  beq_iff_eq.mp (show (bin 654820520473 patchLate18LRLLRIn == (patchLate18LRLLRLIn, patchLate18LRLLRRIn)) = true from by decide +kernel)

theorem patchLate18LRLLChecked : bin 654820262544 patchLate18LRLLIn = (patchLate18LRLLLIn, patchLate18LRLLRIn) :=
  beq_iff_eq.mp (show (bin 654820262544 patchLate18LRLLIn == (patchLate18LRLLLIn, patchLate18LRLLRIn)) = true from by decide +kernel)

theorem patchLate18LRLRLLChecked : groupRows patchLate18LRLRLLIn = patchLate18LRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLRLLIn == patchLate18LRLRLLOut) = true from by decide +kernel)

theorem patchLate18LRLRLRChecked : groupRows patchLate18LRLRLRIn = patchLate18LRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLRLRIn == patchLate18LRLRLROut) = true from by decide +kernel)

theorem patchLate18LRLRLChecked : bin 654821591449 patchLate18LRLRLIn = (patchLate18LRLRLLIn, patchLate18LRLRLRIn) :=
  beq_iff_eq.mp (show (bin 654821591449 patchLate18LRLRLIn == (patchLate18LRLRLLIn, patchLate18LRLRLRIn)) = true from by decide +kernel)

theorem patchLate18LRLRRLChecked : groupRows patchLate18LRLRRLIn = patchLate18LRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLRRLIn == patchLate18LRLRRLOut) = true from by decide +kernel)

theorem patchLate18LRLRRRChecked : groupRows patchLate18LRLRRRIn = patchLate18LRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLRRRIn == patchLate18LRLRRROut) = true from by decide +kernel)

theorem patchLate18LRLRRChecked : bin 654837110101 patchLate18LRLRRIn = (patchLate18LRLRRLIn, patchLate18LRLRRRIn) :=
  beq_iff_eq.mp (show (bin 654837110101 patchLate18LRLRRIn == (patchLate18LRLRRLIn, patchLate18LRLRRRIn)) = true from by decide +kernel)

theorem patchLate18LRLRChecked : bin 654823688464 patchLate18LRLRIn = (patchLate18LRLRLIn, patchLate18LRLRRIn) :=
  beq_iff_eq.mp (show (bin 654823688464 patchLate18LRLRIn == (patchLate18LRLRLIn, patchLate18LRLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
