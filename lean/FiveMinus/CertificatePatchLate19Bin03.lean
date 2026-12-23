module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LLChecked : bin 576478352575987201 patchLate19LLIn = (patchLate19LLLIn, patchLate19LLRIn) :=
  beq_iff_eq.mp (show (bin 576478352575987201 patchLate19LLIn == (patchLate19LLLIn, patchLate19LLRIn)) = true from by decide +kernel)

theorem patchLate19LRLLLLChecked : groupRows patchLate19LRLLLLIn = patchLate19LRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLLLLIn == patchLate19LRLLLLOut) = true from by decide +kernel)

theorem patchLate19LRLLLRChecked : groupRows patchLate19LRLLLRIn = patchLate19LRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLLLRIn == patchLate19LRLLLROut) = true from by decide +kernel)

theorem patchLate19LRLLLChecked : bin 577467355969908743 patchLate19LRLLLIn = (patchLate19LRLLLLIn, patchLate19LRLLLRIn) :=
  beq_iff_eq.mp (show (bin 577467355969908743 patchLate19LRLLLIn == (patchLate19LRLLLLIn, patchLate19LRLLLRIn)) = true from by decide +kernel)

theorem patchLate19LRLLRLChecked : groupRows patchLate19LRLLRLIn = patchLate19LRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLLRLIn == patchLate19LRLLRLOut) = true from by decide +kernel)

theorem patchLate19LRLLRRChecked : groupRows patchLate19LRLLRRIn = patchLate19LRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRLLRRIn == patchLate19LRLLRROut) = true from by decide +kernel)

theorem patchLate19LRLLRChecked : bin 578167435670056961 patchLate19LRLLRIn = (patchLate19LRLLRLIn, patchLate19LRLLRRIn) :=
  beq_iff_eq.mp (show (bin 578167435670056961 patchLate19LRLLRIn == (patchLate19LRLLRLIn, patchLate19LRLLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
