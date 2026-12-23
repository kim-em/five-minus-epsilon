module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LLChecked : bin 618480875792 patchLate18LLIn = (patchLate18LLLIn, patchLate18LLRIn) :=
  beq_iff_eq.mp (show (bin 618480875792 patchLate18LLIn == (patchLate18LLLIn, patchLate18LLRIn)) = true from by decide +kernel)

theorem patchLate18LRLLLLChecked : groupRows patchLate18LRLLLLIn = patchLate18LRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLLLLIn == patchLate18LRLLLLOut) = true from by decide +kernel)

theorem patchLate18LRLLLRChecked : groupRows patchLate18LRLLLRIn = patchLate18LRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LRLLLRIn == patchLate18LRLLLROut) = true from by decide +kernel)

theorem patchLate18LRLLLChecked : bin 653478081058 patchLate18LRLLLIn = (patchLate18LRLLLLIn, patchLate18LRLLLRIn) :=
  beq_iff_eq.mp (show (bin 653478081058 patchLate18LRLLLIn == (patchLate18LRLLLLIn, patchLate18LRLLLRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
