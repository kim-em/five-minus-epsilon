module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LRLChecked : bin 654821333392 patchLate18LRLIn = (patchLate18LRLLIn, patchLate18LRLRIn) :=
  beq_iff_eq.mp (show (bin 654821333392 patchLate18LRLIn == (patchLate18LRLLIn, patchLate18LRLRIn)) = true from by decide +kernel)

theorem patchLate18LRRLLLChecked : groupRows patchLate18LRRLLLIn = patchLate18LRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRLLLIn == patchLate18LRRLLLOut) = true from by decide +kernel)

theorem patchLate18LRRLLRChecked : groupRows patchLate18LRRLLRIn = patchLate18LRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRLLRIn == patchLate18LRRLLROut) = true from by decide +kernel)

theorem patchLate18LRRLLChecked : bin 654839394850 patchLate18LRRLLIn = (patchLate18LRRLLLIn, patchLate18LRRLLRIn) :=
  beq_iff_eq.mp (show (bin 654839394850 patchLate18LRRLLIn == (patchLate18LRRLLLIn, patchLate18LRRLLRIn)) = true from by decide +kernel)

theorem patchLate18LRRLRLChecked : groupRows patchLate18LRRLRLIn = patchLate18LRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRLRLIn == patchLate18LRRLRLOut) = true from by decide +kernel)

theorem patchLate18LRRLRRChecked : groupRows patchLate18LRRLRRIn = patchLate18LRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRLRRIn == patchLate18LRRLRROut) = true from by decide +kernel)

theorem patchLate18LRRLRChecked : bin 654853839121 patchLate18LRRLRIn = (patchLate18LRRLRLIn, patchLate18LRRLRRIn) :=
  beq_iff_eq.mp (show (bin 654853839121 patchLate18LRRLRIn == (patchLate18LRRLRLIn, patchLate18LRRLRRIn)) = true from by decide +kernel)

theorem patchLate18LRRLChecked : bin 654840443408 patchLate18LRRLIn = (patchLate18LRRLLIn, patchLate18LRRLRIn) :=
  beq_iff_eq.mp (show (bin 654840443408 patchLate18LRRLIn == (patchLate18LRRLLIn, patchLate18LRRLRIn)) = true from by decide +kernel)

theorem patchLate18LRRRLLChecked : groupRows patchLate18LRRRLLIn = patchLate18LRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRRLLIn == patchLate18LRRRLLOut) = true from by decide +kernel)

theorem patchLate18LRRRLRChecked : groupRows patchLate18LRRRLRIn = patchLate18LRRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRRLRIn == patchLate18LRRRLROut) = true from by decide +kernel)

theorem patchLate18LRRRLChecked : bin 654857242768 patchLate18LRRRLIn = (patchLate18LRRRLLIn, patchLate18LRRRLRIn) :=
  beq_iff_eq.mp (show (bin 654857242768 patchLate18LRRRLIn == (patchLate18LRRRLLIn, patchLate18LRRRLRIn)) = true from by decide +kernel)

theorem patchLate18LRRRRLChecked : groupRows patchLate18LRRRRLIn = patchLate18LRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRRRLIn == patchLate18LRRRRLOut) = true from by decide +kernel)

theorem patchLate18LRRRRRChecked : groupRows patchLate18LRRRRRIn = patchLate18LRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRRRRRIn == patchLate18LRRRRROut) = true from by decide +kernel)

end FiveMinus.Certificate
