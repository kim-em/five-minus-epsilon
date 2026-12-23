module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LLLLChecked : bin 34368403472 patchLate18LLLLIn = (patchLate18LLLLLIn, patchLate18LLLLRIn) :=
  beq_iff_eq.mp (show (bin 34368403472 patchLate18LLLLIn == (patchLate18LLLLLIn, patchLate18LLLLRIn)) = true from by decide +kernel)

theorem patchLate18LLLRLLLChecked : groupRows patchLate18LLLRLLLIn = patchLate18LLLRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRLLLIn == patchLate18LLLRLLLOut) = true from by decide +kernel)

theorem patchLate18LLLRLLRChecked : groupRows patchLate18LLLRLLRIn = patchLate18LLLRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRLLRIn == patchLate18LLLRLLROut) = true from by decide +kernel)

theorem patchLate18LLLRLLChecked : bin 311226024976 patchLate18LLLRLLIn = (patchLate18LLLRLLLIn, patchLate18LLLRLLRIn) :=
  beq_iff_eq.mp (show (bin 311226024976 patchLate18LLLRLLIn == (patchLate18LLLRLLLIn, patchLate18LLLRLLRIn)) = true from by decide +kernel)

theorem patchLate18LLLRLRChecked : groupRows patchLate18LLLRLRIn = patchLate18LLLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRLRIn == patchLate18LLLRLROut) = true from by decide +kernel)

theorem patchLate18LLLRLChecked : bin 378365367569 patchLate18LLLRLIn = (patchLate18LLLRLLIn, patchLate18LLLRLRIn) :=
  beq_iff_eq.mp (show (bin 378365367569 patchLate18LLLRLIn == (patchLate18LLLRLLIn, patchLate18LLLRLRIn)) = true from by decide +kernel)

theorem patchLate18LLLRRLLChecked : groupRows patchLate18LLLRRLLIn = patchLate18LLLRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRRLLIn == patchLate18LLLRRLLOut) = true from by decide +kernel)

theorem patchLate18LLLRRLRLChecked : groupRows patchLate18LLLRRLRLIn = patchLate18LLLRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRRLRLIn == patchLate18LLLRRLRLOut) = true from by decide +kernel)

theorem patchLate18LLLRRLRRChecked : groupRows patchLate18LLLRRLRRIn = patchLate18LLLRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRRLRRIn == patchLate18LLLRRLRROut) = true from by decide +kernel)

theorem patchLate18LLLRRLRChecked : bin 586370549784 patchLate18LLLRRLRIn = (patchLate18LLLRRLRLIn, patchLate18LLLRRLRRIn) :=
  beq_iff_eq.mp (show (bin 586370549784 patchLate18LLLRRLRIn == (patchLate18LLLRRLRLIn, patchLate18LLLRRLRRIn)) = true from by decide +kernel)

theorem patchLate18LLLRRLChecked : bin 586137503872 patchLate18LLLRRLIn = (patchLate18LLLRRLLIn, patchLate18LLLRRLRIn) :=
  beq_iff_eq.mp (show (bin 586137503872 patchLate18LLLRRLIn == (patchLate18LLLRRLLIn, patchLate18LLLRRLRIn)) = true from by decide +kernel)

theorem patchLate18LLLRRRLChecked : groupRows patchLate18LLLRRRLIn = patchLate18LLLRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRRRLIn == patchLate18LLLRRRLOut) = true from by decide +kernel)

theorem patchLate18LLLRRRRChecked : groupRows patchLate18LLLRRRRIn = patchLate18LLLRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLLRRRRIn == patchLate18LLLRRRROut) = true from by decide +kernel)

theorem patchLate18LLLRRRChecked : bin 618480533648 patchLate18LLLRRRIn = (patchLate18LLLRRRLIn, patchLate18LLLRRRRIn) :=
  beq_iff_eq.mp (show (bin 618480533648 patchLate18LLLRRRIn == (patchLate18LLLRRRLIn, patchLate18LLLRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
