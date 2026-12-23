module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17LRLLLLChecked : groupRows patchLate17LRLLLLIn = patchLate17LRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLLLLIn == patchLate17LRLLLLOut) = true from by decide +kernel)

theorem patchLate17LRLLLRChecked : groupRows patchLate17LRLLLRIn = patchLate17LRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLLLRIn == patchLate17LRLLLROut) = true from by decide +kernel)

theorem patchLate17LRLLLChecked : bin 653210847505 patchLate17LRLLLIn = (patchLate17LRLLLLIn, patchLate17LRLLLRIn) :=
  beq_iff_eq.mp (show (bin 653210847505 patchLate17LRLLLIn == (patchLate17LRLLLLIn, patchLate17LRLLLRIn)) = true from by decide +kernel)

theorem patchLate17LRLLRLChecked : groupRows patchLate17LRLLRLIn = patchLate17LRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLLRLIn == patchLate17LRLLRLOut) = true from by decide +kernel)

theorem patchLate17LRLLRRChecked : groupRows patchLate17LRLLRRIn = patchLate17LRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLLRRIn == patchLate17LRLLRROut) = true from by decide +kernel)

theorem patchLate17LRLLRChecked : bin 653694350131 patchLate17LRLLRIn = (patchLate17LRLLRLIn, patchLate17LRLLRRIn) :=
  beq_iff_eq.mp (show (bin 653694350131 patchLate17LRLLRIn == (patchLate17LRLLRLIn, patchLate17LRLLRRIn)) = true from by decide +kernel)

theorem patchLate17LRLLChecked : bin 653263128849 patchLate17LRLLIn = (patchLate17LRLLLIn, patchLate17LRLLRIn) :=
  beq_iff_eq.mp (show (bin 653263128849 patchLate17LRLLIn == (patchLate17LRLLLIn, patchLate17LRLLRIn)) = true from by decide +kernel)

theorem patchLate17LRLRLLChecked : groupRows patchLate17LRLRLLIn = patchLate17LRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLRLLIn == patchLate17LRLRLLOut) = true from by decide +kernel)

theorem patchLate17LRLRLRChecked : groupRows patchLate17LRLRLRIn = patchLate17LRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLRLRIn == patchLate17LRLRLROut) = true from by decide +kernel)

theorem patchLate17LRLRLChecked : bin 654820540960 patchLate17LRLRLIn = (patchLate17LRLRLLIn, patchLate17LRLRLRIn) :=
  beq_iff_eq.mp (show (bin 654820540960 patchLate17LRLRLIn == (patchLate17LRLRLLIn, patchLate17LRLRLRIn)) = true from by decide +kernel)

theorem patchLate17LRLRRLChecked : groupRows patchLate17LRLRRLIn = patchLate17LRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLRRLIn == patchLate17LRLRRLOut) = true from by decide +kernel)

theorem patchLate17LRLRRRChecked : groupRows patchLate17LRLRRRIn = patchLate17LRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRLRRRIn == patchLate17LRLRRROut) = true from by decide +kernel)

theorem patchLate17LRLRRChecked : bin 654821595409 patchLate17LRLRRIn = (patchLate17LRLRRLIn, patchLate17LRLRRRIn) :=
  beq_iff_eq.mp (show (bin 654821595409 patchLate17LRLRRIn == (patchLate17LRLRRLIn, patchLate17LRLRRRIn)) = true from by decide +kernel)

theorem patchLate17LRLRChecked : bin 654821438352 patchLate17LRLRIn = (patchLate17LRLRLIn, patchLate17LRLRRIn) :=
  beq_iff_eq.mp (show (bin 654821438352 patchLate17LRLRIn == (patchLate17LRLRLIn, patchLate17LRLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
