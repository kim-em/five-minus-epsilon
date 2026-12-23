module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LRLLChecked : bin 577570022751238385 patchLate19LRLLIn = (patchLate19LRLLLIn, patchLate19LRLLRIn) :=
  beq_iff_eq.mp (show (bin 577570022751238385 patchLate19LRLLIn == (patchLate19LRLLLIn, patchLate19LRLLRIn)) = true from by decide +kernel)

theorem patchLate19LRLRLLChecked : groupRows patchLate19LRLRLLIn = patchLate19LRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLRLLIn == patchLate19LRLRLLOut) = true from by decide +kernel)

theorem patchLate19LRLRLRChecked : groupRows patchLate19LRLRLRIn = patchLate19LRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLRLRIn == patchLate19LRLRLROut) = true from by decide +kernel)

theorem patchLate19LRLRLChecked : bin 578593771240026113 patchLate19LRLRLIn = (patchLate19LRLRLLIn, patchLate19LRLRLRIn) :=
  beq_iff_eq.mp (show (bin 578593771240026113 patchLate19LRLRLIn == (patchLate19LRLRLLIn, patchLate19LRLRLRIn)) = true from by decide +kernel)

theorem patchLate19LRLRRLChecked : groupRows patchLate19LRLRRLIn = patchLate19LRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLRRLIn == patchLate19LRLRRLOut) = true from by decide +kernel)

theorem patchLate19LRLRRRChecked : groupRows patchLate19LRLRRRIn = patchLate19LRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLRRRIn == patchLate19LRLRRROut) = true from by decide +kernel)

theorem patchLate19LRLRRChecked : bin 584926888422567937 patchLate19LRLRRIn = (patchLate19LRLRRLIn, patchLate19LRLRRRIn) :=
  beq_iff_eq.mp (show (bin 584926888422567937 patchLate19LRLRRIn == (patchLate19LRLRRLIn, patchLate19LRLRRRIn)) = true from by decide +kernel)

theorem patchLate19LRLRChecked : bin 584360674210117633 patchLate19LRLRIn = (patchLate19LRLRLIn, patchLate19LRLRRIn) :=
  beq_iff_eq.mp (show (bin 584360674210117633 patchLate19LRLRIn == (patchLate19LRLRLIn, patchLate19LRLRRIn)) = true from by decide +kernel)

theorem patchLate19LRLChecked : bin 578171558775746561 patchLate19LRLIn = (patchLate19LRLLIn, patchLate19LRLRIn) :=
  beq_iff_eq.mp (show (bin 578171558775746561 patchLate19LRLIn == (patchLate19LRLLIn, patchLate19LRLRIn)) = true from by decide +kernel)

theorem patchLate19LRRLLChecked : groupRows patchLate19LRRLLIn = patchLate19LRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRRLLIn == patchLate19LRRLLOut) = true from by decide +kernel)

theorem patchLate19LRRLRLChecked : groupRows patchLate19LRRLRLIn = patchLate19LRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRRLRLIn == patchLate19LRRLRLOut) = true from by decide +kernel)

theorem patchLate19LRRLRRChecked : groupRows patchLate19LRRLRRIn = patchLate19LRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRRLRRIn == patchLate19LRRLRROut) = true from by decide +kernel)

end FiveMinus.Certificate
