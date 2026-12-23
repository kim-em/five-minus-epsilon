module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RRRRRLChecked : groupRows patchLate19RRRRRLIn = patchLate19RRRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRRRLIn == patchLate19RRRRRLOut) = true from by decide +kernel)

theorem patchLate19RRRRRRChecked : groupRows patchLate19RRRRRRIn = patchLate19RRRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRRRRIn == patchLate19RRRRRROut) = true from by decide +kernel)

theorem patchLate19RRRRRChecked : bin 664634280922221700043293593262125057 patchLate19RRRRRIn = (patchLate19RRRRRLIn, patchLate19RRRRRRIn) :=
  beq_iff_eq.mp (show (bin 664634280922221700043293593262125057 patchLate19RRRRRIn == (patchLate19RRRRRLIn, patchLate19RRRRRRIn)) = true from by decide +kernel)

theorem patchLate19RRRRChecked : bin 20291695230904732983560807411713 patchLate19RRRRIn = (patchLate19RRRRLIn, patchLate19RRRRRIn) :=
  beq_iff_eq.mp (show (bin 20291695230904732983560807411713 patchLate19RRRRIn == (patchLate19RRRRLIn, patchLate19RRRRRIn)) = true from by decide +kernel)

theorem patchLate19RRRChecked : bin 20283028857069226679091240923165 patchLate19RRRIn = (patchLate19RRRLIn, patchLate19RRRRIn) :=
  beq_iff_eq.mp (show (bin 20283028857069226679091240923165 patchLate19RRRIn == (patchLate19RRRLIn, patchLate19RRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
