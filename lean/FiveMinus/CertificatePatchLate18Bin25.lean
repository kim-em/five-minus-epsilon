module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRRRRLRChecked : bin 659702493969 patchLate18RRRRRLRIn = (patchLate18RRRRRLRLIn, patchLate18RRRRRLRRIn) :=
  beq_iff_eq.mp (show (bin 659702493969 patchLate18RRRRRLRIn == (patchLate18RRRRRLRLIn, patchLate18RRRRRLRRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRLChecked : bin 659702432785 patchLate18RRRRRLIn = (patchLate18RRRRRLLIn, patchLate18RRRRRLRIn) :=
  beq_iff_eq.mp (show (bin 659702432785 patchLate18RRRRRLIn == (patchLate18RRRRRLLIn, patchLate18RRRRRLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRLLLChecked : groupRows patchLate18RRRRRRLLLIn = patchLate18RRRRRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRLLLIn == patchLate18RRRRRRLLLOut) = true from by decide +kernel)

theorem patchLate18RRRRRRLLRChecked : groupRows patchLate18RRRRRRLLRIn = patchLate18RRRRRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRLLRIn == patchLate18RRRRRRLLROut) = true from by decide +kernel)

theorem patchLate18RRRRRRLLChecked : bin 659702755874 patchLate18RRRRRRLLIn = (patchLate18RRRRRRLLLIn, patchLate18RRRRRRLLRIn) :=
  beq_iff_eq.mp (show (bin 659702755874 patchLate18RRRRRRLLIn == (patchLate18RRRRRRLLLIn, patchLate18RRRRRRLLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRLRLChecked : groupRows patchLate18RRRRRRLRLIn = patchLate18RRRRRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRLRLIn == patchLate18RRRRRRLRLOut) = true from by decide +kernel)

theorem patchLate18RRRRRRLRRChecked : groupRows patchLate18RRRRRRLRRIn = patchLate18RRRRRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRLRRIn == patchLate18RRRRRRLRROut) = true from by decide +kernel)

theorem patchLate18RRRRRRLRChecked : bin 659706622498 patchLate18RRRRRRLRIn = (patchLate18RRRRRRLRLIn, patchLate18RRRRRRLRRIn) :=
  beq_iff_eq.mp (show (bin 659706622498 patchLate18RRRRRRLRIn == (patchLate18RRRRRRLRLIn, patchLate18RRRRRRLRRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRLChecked : bin 659702780432 patchLate18RRRRRRLIn = (patchLate18RRRRRRLLIn, patchLate18RRRRRRLRIn) :=
  beq_iff_eq.mp (show (bin 659702780432 patchLate18RRRRRRLIn == (patchLate18RRRRRRLLIn, patchLate18RRRRRRLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRRLLChecked : groupRows patchLate18RRRRRRRLLIn = patchLate18RRRRRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRRLLIn == patchLate18RRRRRRRLLOut) = true from by decide +kernel)

theorem patchLate18RRRRRRRLRChecked : groupRows patchLate18RRRRRRRLRIn = patchLate18RRRRRRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRRLRIn == patchLate18RRRRRRRLROut) = true from by decide +kernel)

end FiveMinus.Certificate
