module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLRRRLLLChecked : groupRows patchLate18RLRRRLLLIn = patchLate18RLRRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRRLLLIn == patchLate18RLRRRLLLOut) = true from by decide +kernel)

theorem patchLate18RLRRRLLRChecked : groupRows patchLate18RLRRRLLRIn = patchLate18RLRRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRRLLRIn == patchLate18RLRRRLLROut) = true from by decide +kernel)

theorem patchLate18RLRRRLLChecked : bin 655411656840 patchLate18RLRRRLLIn = (patchLate18RLRRRLLLIn, patchLate18RLRRRLLRIn) :=
  beq_iff_eq.mp (show (bin 655411656840 patchLate18RLRRRLLIn == (patchLate18RLRRRLLLIn, patchLate18RLRRRLLRIn)) = true from by decide +kernel)

theorem patchLate18RLRRRLRLChecked : groupRows patchLate18RLRRRLRLIn = patchLate18RLRRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRRLRLIn == patchLate18RLRRRLRLOut) = true from by decide +kernel)

theorem patchLate18RLRRRLRRChecked : groupRows patchLate18RLRRRLRRIn = patchLate18RLRRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRRLRRIn == patchLate18RLRRRLRROut) = true from by decide +kernel)

theorem patchLate18RLRRRLRChecked : bin 655411917346 patchLate18RLRRRLRIn = (patchLate18RLRRRLRLIn, patchLate18RLRRRLRRIn) :=
  beq_iff_eq.mp (show (bin 655411917346 patchLate18RLRRRLRIn == (patchLate18RLRRRLRLIn, patchLate18RLRRRLRRIn)) = true from by decide +kernel)

theorem patchLate18RLRRRLChecked : bin 655411661073 patchLate18RLRRRLIn = (patchLate18RLRRRLLIn, patchLate18RLRRRLRIn) :=
  beq_iff_eq.mp (show (bin 655411661073 patchLate18RLRRRLIn == (patchLate18RLRRRLLIn, patchLate18RLRRRLRIn)) = true from by decide +kernel)

theorem patchLate18RLRRRRLLChecked : groupRows patchLate18RLRRRRLLIn = patchLate18RLRRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRRRLLIn == patchLate18RLRRRRLLOut) = true from by decide +kernel)

theorem patchLate18RLRRRRLRChecked : groupRows patchLate18RLRRRRLRIn = patchLate18RLRRRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRRRLRIn == patchLate18RLRRRRLROut) = true from by decide +kernel)

theorem patchLate18RLRRRRLChecked : bin 655411984400 patchLate18RLRRRRLIn = (patchLate18RLRRRRLLIn, patchLate18RLRRRRLRIn) :=
  beq_iff_eq.mp (show (bin 655411984400 patchLate18RLRRRRLIn == (patchLate18RLRRRRLLIn, patchLate18RLRRRRLRIn)) = true from by decide +kernel)

theorem patchLate18RLRRRRRChecked : groupRows patchLate18RLRRRRRIn = patchLate18RLRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRRRRIn == patchLate18RLRRRRROut) = true from by decide +kernel)

theorem patchLate18RLRRRRChecked : bin 655412007440 patchLate18RLRRRRIn = (patchLate18RLRRRRLIn, patchLate18RLRRRRRIn) :=
  beq_iff_eq.mp (show (bin 655412007440 patchLate18RLRRRRIn == (patchLate18RLRRRRLIn, patchLate18RLRRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
