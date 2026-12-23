module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LLRRRLChecked : groupRows patchLate19LLRRRLIn = patchLate19LLRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRRRLIn == patchLate19LLRRRLOut) = true from by decide +kernel)

theorem patchLate19LLRRRRChecked : groupRows patchLate19LLRRRRIn = patchLate19LLRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRRRRIn == patchLate19LLRRRROut) = true from by decide +kernel)

theorem patchLate19LLRRRChecked : bin 576729029583859713 patchLate19LLRRRIn = (patchLate19LLRRRLIn, patchLate19LLRRRRIn) :=
  beq_iff_eq.mp (show (bin 576729029583859713 patchLate19LLRRRIn == (patchLate19LLRRRLIn, patchLate19LLRRRRIn)) = true from by decide +kernel)

theorem patchLate19LLRRChecked : bin 576725597828970525 patchLate19LLRRIn = (patchLate19LLRRLIn, patchLate19LLRRRIn) :=
  beq_iff_eq.mp (show (bin 576725597828970525 patchLate19LLRRIn == (patchLate19LLRRLIn, patchLate19LLRRRIn)) = true from by decide +kernel)

theorem patchLate19LLRChecked : bin 576482726095253511 patchLate19LLRIn = (patchLate19LLRLIn, patchLate19LLRRIn) :=
  beq_iff_eq.mp (show (bin 576482726095253511 patchLate19LLRIn == (patchLate19LLRLIn, patchLate19LLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
