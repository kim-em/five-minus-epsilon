module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17LRLChecked : bin 654820284688 patchLate17LRLIn = (patchLate17LRLLIn, patchLate17LRLRIn) :=
  beq_iff_eq.mp (show (bin 654820284688 patchLate17LRLIn == (patchLate17LRLLIn, patchLate17LRLRIn)) = true from by decide +kernel)

theorem patchLate17LRRLLLChecked : groupRows patchLate17LRRLLLIn = patchLate17LRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRLLLIn == patchLate17LRRLLLOut) = true from by decide +kernel)

theorem patchLate17LRRLLRChecked : groupRows patchLate17LRRLLRIn = patchLate17LRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRLLRIn == patchLate17LRRLLROut) = true from by decide +kernel)

theorem patchLate17LRRLLChecked : bin 654837102608 patchLate17LRRLLIn = (patchLate17LRRLLLIn, patchLate17LRRLLRIn) :=
  beq_iff_eq.mp (show (bin 654837102608 patchLate17LRRLLIn == (patchLate17LRRLLLIn, patchLate17LRRLLRIn)) = true from by decide +kernel)

theorem patchLate17LRRLRLChecked : groupRows patchLate17LRRLRLIn = patchLate17LRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRLRLIn == patchLate17LRRLRLOut) = true from by decide +kernel)

theorem patchLate17LRRLRRChecked : groupRows patchLate17LRRLRRIn = patchLate17LRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRLRRIn == patchLate17LRRLRROut) = true from by decide +kernel)

theorem patchLate17LRRLRChecked : bin 654839345808 patchLate17LRRLRIn = (patchLate17LRRLRLIn, patchLate17LRRLRRIn) :=
  beq_iff_eq.mp (show (bin 654839345808 patchLate17LRRLRIn == (patchLate17LRRLRLIn, patchLate17LRRLRRIn)) = true from by decide +kernel)

theorem patchLate17LRRLChecked : bin 654837324176 patchLate17LRRLIn = (patchLate17LRRLLIn, patchLate17LRRLRIn) :=
  beq_iff_eq.mp (show (bin 654837324176 patchLate17LRRLIn == (patchLate17LRRLLIn, patchLate17LRRLRIn)) = true from by decide +kernel)

theorem patchLate17LRRRLLChecked : groupRows patchLate17LRRRLLIn = patchLate17LRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRRLLIn == patchLate17LRRRLLOut) = true from by decide +kernel)

theorem patchLate17LRRRLRChecked : groupRows patchLate17LRRRLRIn = patchLate17LRRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRRLRIn == patchLate17LRRRLROut) = true from by decide +kernel)

theorem patchLate17LRRRLChecked : bin 654853812752 patchLate17LRRRLIn = (patchLate17LRRRLLIn, patchLate17LRRRLRIn) :=
  beq_iff_eq.mp (show (bin 654853812752 patchLate17LRRRLIn == (patchLate17LRRRLLIn, patchLate17LRRRLRIn)) = true from by decide +kernel)

theorem patchLate17LRRRRLChecked : groupRows patchLate17LRRRRLIn = patchLate17LRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRRRLIn == patchLate17LRRRRLOut) = true from by decide +kernel)

theorem patchLate17LRRRRRChecked : groupRows patchLate17LRRRRRIn = patchLate17LRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LRRRRRIn == patchLate17LRRRRROut) = true from by decide +kernel)

theorem patchLate17LRRRRChecked : bin 654856960128 patchLate17LRRRRIn = (patchLate17LRRRRLIn, patchLate17LRRRRRIn) :=
  beq_iff_eq.mp (show (bin 654856960128 patchLate17LRRRRIn == (patchLate17LRRRRLIn, patchLate17LRRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
