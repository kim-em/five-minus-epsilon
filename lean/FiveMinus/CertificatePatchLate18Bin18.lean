module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLRRRChecked : bin 655411939345 patchLate18RLRRRIn = (patchLate18RLRRRLIn, patchLate18RLRRRRIn) :=
  beq_iff_eq.mp (show (bin 655411939345 patchLate18RLRRRIn == (patchLate18RLRRRLIn, patchLate18RLRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
