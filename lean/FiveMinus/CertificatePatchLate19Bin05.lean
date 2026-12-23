module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LRRLRChecked : bin 18890042656372174123037 patchLate19LRRLRIn = (patchLate19LRRLRLIn, patchLate19LRRLRRIn) :=
  beq_iff_eq.mp (show (bin 18890042656372174123037 patchLate19LRRLRIn == (patchLate19LRRLRLIn, patchLate19LRRLRRIn)) = true from by decide +kernel)

theorem patchLate19LRRLChecked : bin 18890042656144278192097 patchLate19LRRLIn = (patchLate19LRRLLIn, patchLate19LRRLRIn) :=
  beq_iff_eq.mp (show (bin 18890042656144278192097 patchLate19LRRLIn == (patchLate19LRRLLIn, patchLate19LRRLRIn)) = true from by decide +kernel)

theorem patchLate19LRRRLChecked : groupRows patchLate19LRRRLIn = patchLate19LRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRRRLIn == patchLate19LRRRLOut) = true from by decide +kernel)

theorem patchLate19LRRRRLChecked : groupRows patchLate19LRRRRLIn = patchLate19LRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRRRRLIn == patchLate19LRRRRLOut) = true from by decide +kernel)

theorem patchLate19LRRRRRChecked : groupRows patchLate19LRRRRRIn = patchLate19LRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LRRRRRIn == patchLate19LRRRRROut) = true from by decide +kernel)

theorem patchLate19LRRRRChecked : bin 18890044521951336329217 patchLate19LRRRRIn = (patchLate19LRRRRLIn, patchLate19LRRRRRIn) :=
  beq_iff_eq.mp (show (bin 18890044521951336329217 patchLate19LRRRRIn == (patchLate19LRRRRLIn, patchLate19LRRRRRIn)) = true from by decide +kernel)

theorem patchLate19LRRRChecked : bin 18890043501621725392897 patchLate19LRRRIn = (patchLate19LRRRLIn, patchLate19LRRRRIn) :=
  beq_iff_eq.mp (show (bin 18890043501621725392897 patchLate19LRRRIn == (patchLate19LRRRLIn, patchLate19LRRRRIn)) = true from by decide +kernel)

theorem patchLate19LRRChecked : bin 18890043395045114019329 patchLate19LRRIn = (patchLate19LRRLIn, patchLate19LRRRIn) :=
  beq_iff_eq.mp (show (bin 18890043395045114019329 patchLate19LRRIn == (patchLate19LRRLIn, patchLate19LRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
