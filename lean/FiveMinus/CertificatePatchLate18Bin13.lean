module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLLChecked : bin 655125676576 patchLate18RLLIn = (patchLate18RLLLIn, patchLate18RLLRIn) :=
  beq_iff_eq.mp (show (bin 655125676576 patchLate18RLLIn == (patchLate18RLLLIn, patchLate18RLLRIn)) = true from by decide +kernel)

theorem patchLate18RLRLLLLChecked : groupRows patchLate18RLRLLLLIn = patchLate18RLRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLLLLIn == patchLate18RLRLLLLOut) = true from by decide +kernel)

theorem patchLate18RLRLLLRChecked : groupRows patchLate18RLRLLLRIn = patchLate18RLRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLLLRIn == patchLate18RLRLLLROut) = true from by decide +kernel)

theorem patchLate18RLRLLLChecked : bin 655360557593 patchLate18RLRLLLIn = (patchLate18RLRLLLLIn, patchLate18RLRLLLRIn) :=
  beq_iff_eq.mp (show (bin 655360557593 patchLate18RLRLLLIn == (patchLate18RLRLLLLIn, patchLate18RLRLLLRIn)) = true from by decide +kernel)

theorem patchLate18RLRLLRLChecked : groupRows patchLate18RLRLLRLIn = patchLate18RLRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLLRLIn == patchLate18RLRLLRLOut) = true from by decide +kernel)

theorem patchLate18RLRLLRRChecked : groupRows patchLate18RLRLLRRIn = patchLate18RLRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLLRRIn == patchLate18RLRLLRROut) = true from by decide +kernel)

theorem patchLate18RLRLLRChecked : bin 655390750992 patchLate18RLRLLRIn = (patchLate18RLRLLRLIn, patchLate18RLRLLRRIn) :=
  beq_iff_eq.mp (show (bin 655390750992 patchLate18RLRLLRIn == (patchLate18RLRLLRLIn, patchLate18RLRLLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
