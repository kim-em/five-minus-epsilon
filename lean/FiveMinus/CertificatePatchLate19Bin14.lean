module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RRChecked : bin 620046775149024276631285761 patchLate19RRIn = (patchLate19RRLIn, patchLate19RRRIn) :=
  beq_iff_eq.mp (show (bin 620046775149024276631285761 patchLate19RRIn == (patchLate19RRLIn, patchLate19RRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
