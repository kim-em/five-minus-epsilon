module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRRRRChecked : bin 659702518289 patchLate18RRRRRIn = (patchLate18RRRRRLIn, patchLate18RRRRRRIn) :=
  beq_iff_eq.mp (show (bin 659702518289 patchLate18RRRRRIn == (patchLate18RRRRRLIn, patchLate18RRRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
