module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LLLRChecked : bin 18675172145183 patchLate19LLLRIn = (patchLate19LLLRLIn, patchLate19LLLRRIn) :=
  beq_iff_eq.mp (show (bin 18675172145183 patchLate19LLLRIn == (patchLate19LLLRLIn, patchLate19LLLRRIn)) = true from by decide +kernel)

theorem patchLate19LLLChecked : bin 17657415069697 patchLate19LLLIn = (patchLate19LLLLIn, patchLate19LLLRIn) :=
  beq_iff_eq.mp (show (bin 17657415069697 patchLate19LLLIn == (patchLate19LLLLIn, patchLate19LLLRIn)) = true from by decide +kernel)

theorem patchLate19LLRLLLChecked : groupRows patchLate19LLRLLLIn = patchLate19LLRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRLLLIn == patchLate19LLRLLLOut) = true from by decide +kernel)

theorem patchLate19LLRLLRChecked : groupRows patchLate19LLRLLRIn = patchLate19LLRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRLLRIn == patchLate19LLRLLROut) = true from by decide +kernel)

theorem patchLate19LLRLLChecked : bin 576478378344873521 patchLate19LLRLLIn = (patchLate19LLRLLLIn, patchLate19LLRLLRIn) :=
  beq_iff_eq.mp (show (bin 576478378344873521 patchLate19LLRLLIn == (patchLate19LLRLLLIn, patchLate19LLRLLRIn)) = true from by decide +kernel)

theorem patchLate19LLRLRLChecked : groupRows patchLate19LLRLRLIn = patchLate19LLRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRLRLIn == patchLate19LLRLRLOut) = true from by decide +kernel)

theorem patchLate19LLRLRRChecked : groupRows patchLate19LLRLRRIn = patchLate19LLRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRLRRIn == patchLate19LLRLRROut) = true from by decide +kernel)

theorem patchLate19LLRLRChecked : bin 576479307358564383 patchLate19LLRLRIn = (patchLate19LLRLRLIn, patchLate19LLRLRRIn) :=
  beq_iff_eq.mp (show (bin 576479307358564383 patchLate19LLRLRIn == (patchLate19LLRLRLIn, patchLate19LLRLRRIn)) = true from by decide +kernel)

theorem patchLate19LLRLChecked : bin 576478585575865863 patchLate19LLRLIn = (patchLate19LLRLLIn, patchLate19LLRLRIn) :=
  beq_iff_eq.mp (show (bin 576478585575865863 patchLate19LLRLIn == (patchLate19LLRLLIn, patchLate19LLRLRIn)) = true from by decide +kernel)

theorem patchLate19LLRRLLChecked : groupRows patchLate19LLRRLLIn = patchLate19LLRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRRLLIn == patchLate19LLRRLLOut) = true from by decide +kernel)

theorem patchLate19LLRRLRChecked : groupRows patchLate19LLRRLRIn = patchLate19LLRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLRRLRIn == patchLate19LLRRLROut) = true from by decide +kernel)

theorem patchLate19LLRRLChecked : bin 576724700088008193 patchLate19LLRRLIn = (patchLate19LLRRLLIn, patchLate19LLRRLRIn) :=
  beq_iff_eq.mp (show (bin 576724700088008193 patchLate19LLRRLIn == (patchLate19LLRRLLIn, patchLate19LLRRLRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
