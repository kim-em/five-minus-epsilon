module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LLLRRChecked : bin 586405922952 patchLate18LLLRRIn = (patchLate18LLLRRLIn, patchLate18LLLRRRIn) :=
  beq_iff_eq.mp (show (bin 586405922952 patchLate18LLLRRIn == (patchLate18LLLRRLIn, patchLate18LLLRRRIn)) = true from by decide +kernel)

theorem patchLate18LLLRChecked : bin 586103949329 patchLate18LLLRIn = (patchLate18LLLRLIn, patchLate18LLLRRIn) :=
  beq_iff_eq.mp (show (bin 586103949329 patchLate18LLLRIn == (patchLate18LLLRLIn, patchLate18LLLRRIn)) = true from by decide +kernel)

theorem patchLate18LLLChecked : bin 309645820945 patchLate18LLLIn = (patchLate18LLLLIn, patchLate18LLLRIn) :=
  beq_iff_eq.mp (show (bin 309645820945 patchLate18LLLIn == (patchLate18LLLLIn, patchLate18LLLRIn)) = true from by decide +kernel)

theorem patchLate18LLRLLLChecked : groupRows patchLate18LLRLLLIn = patchLate18LLRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRLLLIn == patchLate18LLRLLLOut) = true from by decide +kernel)

theorem patchLate18LLRLLRChecked : groupRows patchLate18LLRLLRIn = patchLate18LLRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRLLRIn == patchLate18LLRLLROut) = true from by decide +kernel)

end FiveMinus.Certificate
