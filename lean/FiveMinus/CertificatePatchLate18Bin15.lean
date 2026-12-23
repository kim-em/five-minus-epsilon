module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLRLChecked : bin 655390946064 patchLate18RLRLIn = (patchLate18RLRLLIn, patchLate18RLRLRIn) :=
  beq_iff_eq.mp (show (bin 655390946064 patchLate18RLRLIn == (patchLate18RLRLLIn, patchLate18RLRLRIn)) = true from by decide +kernel)

theorem patchLate18RLRRLLLLChecked : groupRows patchLate18RLRRLLLLIn = patchLate18RLRRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLLLLIn == patchLate18RLRRLLLLOut) = true from by decide +kernel)

theorem patchLate18RLRRLLLRChecked : groupRows patchLate18RLRRLLLRIn = patchLate18RLRRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLLLRIn == patchLate18RLRRLLLROut) = true from by decide +kernel)

theorem patchLate18RLRRLLLChecked : bin 655407534609 patchLate18RLRRLLLIn = (patchLate18RLRRLLLLIn, patchLate18RLRRLLLRIn) :=
  beq_iff_eq.mp (show (bin 655407534609 patchLate18RLRRLLLIn == (patchLate18RLRRLLLLIn, patchLate18RLRRLLLRIn)) = true from by decide +kernel)

theorem patchLate18RLRRLLRLChecked : groupRows patchLate18RLRRLLRLIn = patchLate18RLRRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLLRLIn == patchLate18RLRRLLRLOut) = true from by decide +kernel)

theorem patchLate18RLRRLLRRChecked : groupRows patchLate18RLRRLLRRIn = patchLate18RLRRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRRLLRRIn == patchLate18RLRRLLRROut) = true from by decide +kernel)

theorem patchLate18RLRRLLRChecked : bin 655407723408 patchLate18RLRRLLRIn = (patchLate18RLRRLLRLIn, patchLate18RLRRLLRRIn) :=
  beq_iff_eq.mp (show (bin 655407723408 patchLate18RLRRLLRIn == (patchLate18RLRRLLRLIn, patchLate18RLRRLLRRIn)) = true from by decide +kernel)

theorem patchLate18RLRRLLChecked : bin 655407547024 patchLate18RLRRLLIn = (patchLate18RLRRLLLIn, patchLate18RLRRLLRIn) :=
  beq_iff_eq.mp (show (bin 655407547024 patchLate18RLRRLLIn == (patchLate18RLRRLLLIn, patchLate18RLRRLLRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
