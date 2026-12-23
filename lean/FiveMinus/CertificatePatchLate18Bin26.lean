module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRRRRRRLChecked : bin 659706628369 patchLate18RRRRRRRLIn = (patchLate18RRRRRRRLLIn, patchLate18RRRRRRRLRIn) :=
  beq_iff_eq.mp (show (bin 659706628369 patchLate18RRRRRRRLIn == (patchLate18RRRRRRRLLIn, patchLate18RRRRRRRLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRRRLChecked : groupRows patchLate18RRRRRRRRLIn = patchLate18RRRRRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRRRLIn == patchLate18RRRRRRRRLOut) = true from by decide +kernel)

theorem patchLate18RRRRRRRRRLChecked : groupRows patchLate18RRRRRRRRRLIn = patchLate18RRRRRRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRRRRLIn == patchLate18RRRRRRRRRLOut) = true from by decide +kernel)

theorem patchLate18RRRRRRRRRRChecked : groupRows patchLate18RRRRRRRRRRIn = patchLate18RRRRRRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRRRRRRIn == patchLate18RRRRRRRRRROut) = true from by decide +kernel)

theorem patchLate18RRRRRRRRRChecked : bin 659706974754 patchLate18RRRRRRRRRIn = (patchLate18RRRRRRRRRLIn, patchLate18RRRRRRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659706974754 patchLate18RRRRRRRRRIn == (patchLate18RRRRRRRRRLIn, patchLate18RRRRRRRRRRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRRRChecked : bin 659706951953 patchLate18RRRRRRRRIn = (patchLate18RRRRRRRRLIn, patchLate18RRRRRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659706951953 patchLate18RRRRRRRRIn == (patchLate18RRRRRRRRLIn, patchLate18RRRRRRRRRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRRChecked : bin 659706950160 patchLate18RRRRRRRIn = (patchLate18RRRRRRRLIn, patchLate18RRRRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659706950160 patchLate18RRRRRRRIn == (patchLate18RRRRRRRLIn, patchLate18RRRRRRRRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRRChecked : bin 659706626576 patchLate18RRRRRRIn = (patchLate18RRRRRRLIn, patchLate18RRRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659706626576 patchLate18RRRRRRIn == (patchLate18RRRRRRLIn, patchLate18RRRRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
