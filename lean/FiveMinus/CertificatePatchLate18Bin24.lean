module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRRRLLChecked : bin 659652448912 patchLate18RRRRLLIn = (patchLate18RRRRLLLIn, patchLate18RRRRLLRIn) :=
  beq_iff_eq.mp (show (bin 659652448912 patchLate18RRRRLLIn == (patchLate18RRRRLLLIn, patchLate18RRRRLLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRLRLChecked : groupRows patchLate18RRRRLRLIn = patchLate18RRRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRLRLIn == patchLate18RRRRLRLOut) = true from by decide +kernel)

theorem patchLate18RRRRLRRChecked : groupRows patchLate18RRRRLRRIn = patchLate18RRRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRLRRIn == patchLate18RRRRLRROut) = true from by decide +kernel)

theorem patchLate18RRRRLRChecked : bin 659653474585 patchLate18RRRRLRIn = (patchLate18RRRRLRLIn, patchLate18RRRRLRRIn) :=
  beq_iff_eq.mp (show (bin 659653474585 patchLate18RRRRLRIn == (patchLate18RRRRLRLIn, patchLate18RRRRLRRIn)) = true from by decide +kernel)

theorem patchLate18RRRRLChecked : bin 659653276304 patchLate18RRRRLIn = (patchLate18RRRRLLIn, patchLate18RRRRLRIn) :=
  beq_iff_eq.mp (show (bin 659653276304 patchLate18RRRRLIn == (patchLate18RRRRLLIn, patchLate18RRRRLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRLLLChecked : groupRows patchLate18RRRRRLLLIn = patchLate18RRRRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRLLLIn == patchLate18RRRRRLLLOut) = true from by decide +kernel)

theorem patchLate18RRRRRLLRLChecked : groupRows patchLate18RRRRRLLRLIn = patchLate18RRRRRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRLLRLIn == patchLate18RRRRRLLRLOut) = true from by decide +kernel)

theorem patchLate18RRRRRLLRRChecked : groupRows patchLate18RRRRRLLRRIn = patchLate18RRRRRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRLLRRIn == patchLate18RRRRRLLRROut) = true from by decide +kernel)

theorem patchLate18RRRRRLLRChecked : bin 659702428473 patchLate18RRRRRLLRIn = (patchLate18RRRRRLLRLIn, patchLate18RRRRRLLRRIn) :=
  beq_iff_eq.mp (show (bin 659702428473 patchLate18RRRRRLLRIn == (patchLate18RRRRRLLRLIn, patchLate18RRRRRLLRRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRLLChecked : bin 659656644881 patchLate18RRRRRLLIn = (patchLate18RRRRRLLLIn, patchLate18RRRRRLLRIn) :=
  beq_iff_eq.mp (show (bin 659656644881 patchLate18RRRRRLLIn == (patchLate18RRRRRLLLIn, patchLate18RRRRRLLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRLRLLChecked : groupRows patchLate18RRRRRLRLLIn = patchLate18RRRRRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRLRLLIn == patchLate18RRRRRLRLLOut) = true from by decide +kernel)

theorem patchLate18RRRRRLRLRChecked : groupRows patchLate18RRRRRLRLRIn = patchLate18RRRRRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRLRLRIn == patchLate18RRRRRLRLROut) = true from by decide +kernel)

theorem patchLate18RRRRRLRLChecked : bin 659702452777 patchLate18RRRRRLRLIn = (patchLate18RRRRRLRLLIn, patchLate18RRRRRLRLRIn) :=
  beq_iff_eq.mp (show (bin 659702452777 patchLate18RRRRRLRLIn == (patchLate18RRRRRLRLLIn, patchLate18RRRRRLRLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRRLRRLChecked : groupRows patchLate18RRRRRLRRLIn = patchLate18RRRRRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRLRRLIn == patchLate18RRRRRLRRLOut) = true from by decide +kernel)

theorem patchLate18RRRRRLRRRChecked : groupRows patchLate18RRRRRLRRRIn = patchLate18RRRRRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRRLRRRIn == patchLate18RRRRRLRRROut) = true from by decide +kernel)

theorem patchLate18RRRRRLRRChecked : bin 659702501929 patchLate18RRRRRLRRIn = (patchLate18RRRRRLRRLIn, patchLate18RRRRRLRRRIn) :=
  beq_iff_eq.mp (show (bin 659702501929 patchLate18RRRRRLRRIn == (patchLate18RRRRRLRRLIn, patchLate18RRRRRLRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
