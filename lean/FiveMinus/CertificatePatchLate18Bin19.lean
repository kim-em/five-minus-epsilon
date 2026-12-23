module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLRRChecked : bin 655410890896 patchLate18RLRRIn = (patchLate18RLRRLIn, patchLate18RLRRRIn) :=
  beq_iff_eq.mp (show (bin 655410890896 patchLate18RLRRIn == (patchLate18RLRRLIn, patchLate18RLRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
