module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17LLRRChecked : bin 652978193040 patchLate17LLRRIn = (patchLate17LLRRLIn, patchLate17LLRRRIn) :=
  beq_iff_eq.mp (show (bin 652978193040 patchLate17LLRRIn == (patchLate17LLRRLIn, patchLate17LLRRRIn)) = true from by decide +kernel)

theorem patchLate17LLRChecked : bin 652942280832 patchLate17LLRIn = (patchLate17LLRLIn, patchLate17LLRRIn) :=
  beq_iff_eq.mp (show (bin 652942280832 patchLate17LLRIn == (patchLate17LLRLIn, patchLate17LLRRIn)) = true from by decide +kernel)

theorem patchLate17LLChecked : bin 618480535952 patchLate17LLIn = (patchLate17LLLIn, patchLate17LLRIn) :=
  beq_iff_eq.mp (show (bin 618480535952 patchLate17LLIn == (patchLate17LLLIn, patchLate17LLRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
