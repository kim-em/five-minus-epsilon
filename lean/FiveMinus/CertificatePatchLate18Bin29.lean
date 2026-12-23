module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRRChecked : bin 659652162457 patchLate18RRRIn = (patchLate18RRRLIn, patchLate18RRRRIn) :=
  beq_iff_eq.mp (show (bin 659652162457 patchLate18RRRIn == (patchLate18RRRLIn, patchLate18RRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
