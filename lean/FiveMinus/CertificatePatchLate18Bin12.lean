module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLLRRLRChecked : groupRows patchLate18RLLRRLRIn = patchLate18RLLRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRRLRIn == patchLate18RLLRRLROut) = true from by decide +kernel)

theorem patchLate18RLLRRLChecked : bin 655358199936 patchLate18RLLRRLIn = (patchLate18RLLRRLLIn, patchLate18RLLRRLRIn) :=
  beq_iff_eq.mp (show (bin 655358199936 patchLate18RLLRRLIn == (patchLate18RLLRRLLIn, patchLate18RLLRRLRIn)) = true from by decide +kernel)

theorem patchLate18RLLRRRLChecked : groupRows patchLate18RLLRRRLIn = patchLate18RLLRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRRRLIn == patchLate18RLLRRRLOut) = true from by decide +kernel)

theorem patchLate18RLLRRRRChecked : groupRows patchLate18RLLRRRRIn = patchLate18RLLRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRRRRIn == patchLate18RLLRRRROut) = true from by decide +kernel)

theorem patchLate18RLLRRRChecked : bin 655358460569 patchLate18RLLRRRIn = (patchLate18RLLRRRLIn, patchLate18RLLRRRRIn) :=
  beq_iff_eq.mp (show (bin 655358460569 patchLate18RLLRRRIn == (patchLate18RLLRRRLIn, patchLate18RLLRRRRIn)) = true from by decide +kernel)

theorem patchLate18RLLRRChecked : bin 655358322960 patchLate18RLLRRIn = (patchLate18RLLRRLIn, patchLate18RLLRRRIn) :=
  beq_iff_eq.mp (show (bin 655358322960 patchLate18RLLRRIn == (patchLate18RLLRRLIn, patchLate18RLLRRRIn)) = true from by decide +kernel)

theorem patchLate18RLLRChecked : bin 655358177817 patchLate18RLLRIn = (patchLate18RLLRLIn, patchLate18RLLRRIn) :=
  beq_iff_eq.mp (show (bin 655358177817 patchLate18RLLRIn == (patchLate18RLLRLIn, patchLate18RLLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
