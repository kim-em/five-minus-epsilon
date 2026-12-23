module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRRRChecked : bin 659656317209 patchLate18RRRRIn = (patchLate18RRRRLIn, patchLate18RRRRRIn) :=
  beq_iff_eq.mp (show (bin 659656317209 patchLate18RRRRIn == (patchLate18RRRRLIn, patchLate18RRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
