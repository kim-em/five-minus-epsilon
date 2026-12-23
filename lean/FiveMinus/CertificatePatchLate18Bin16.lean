module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLRRLRLLChecked : groupRows patchLate18RLRRLRLLIn = patchLate18RLRRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLRLLIn == patchLate18RLRRLRLLOut) = true from by decide +kernel)

theorem patchLate18RLRRLRLRChecked : groupRows patchLate18RLRRLRLRIn = patchLate18RLRRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLRLRIn == patchLate18RLRRLRLROut) = true from by decide +kernel)

theorem patchLate18RLRRLRLChecked : bin 655410608401 patchLate18RLRRLRLIn = (patchLate18RLRRLRLLIn, patchLate18RLRRLRLRIn) :=
  beq_iff_eq.mp (show (bin 655410608401 patchLate18RLRRLRLIn == (patchLate18RLRRLRLLIn, patchLate18RLRRLRLRIn)) = true from by decide +kernel)

theorem patchLate18RLRRLRRLChecked : groupRows patchLate18RLRRLRRLIn = patchLate18RLRRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLRRLIn == patchLate18RLRRLRRLOut) = true from by decide +kernel)

theorem patchLate18RLRRLRRRChecked : groupRows patchLate18RLRRLRRRIn = patchLate18RLRRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLRRRIn == patchLate18RLRRLRRROut) = true from by decide +kernel)

theorem patchLate18RLRRLRRChecked : bin 655410869009 patchLate18RLRRLRRIn = (patchLate18RLRRLRRLIn, patchLate18RLRRLRRRIn) :=
  beq_iff_eq.mp (show (bin 655410869009 patchLate18RLRRLRRIn == (patchLate18RLRRLRRLIn, patchLate18RLRRLRRRIn)) = true from by decide +kernel)

theorem patchLate18RLRRLRChecked : bin 655410627089 patchLate18RLRRLRIn = (patchLate18RLRRLRLIn, patchLate18RLRRLRRIn) :=
  beq_iff_eq.mp (show (bin 655410627089 patchLate18RLRRLRIn == (patchLate18RLRRLRLIn, patchLate18RLRRLRRIn)) = true from by decide +kernel)

theorem patchLate18RLRRLChecked : bin 655407745424 patchLate18RLRRLIn = (patchLate18RLRRLLIn, patchLate18RLRRLRIn) :=
  beq_iff_eq.mp (show (bin 655407745424 patchLate18RLRRLIn == (patchLate18RLRRLLIn, patchLate18RLRRLRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
