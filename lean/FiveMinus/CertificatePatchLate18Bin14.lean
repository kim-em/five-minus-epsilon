module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLRLLChecked : bin 655390688324 patchLate18RLRLLIn = (patchLate18RLRLLLIn, patchLate18RLRLLRIn) :=
  beq_iff_eq.mp (show (bin 655390688324 patchLate18RLRLLIn == (patchLate18RLRLLLIn, patchLate18RLRLLRIn)) = true from by decide +kernel)

theorem patchLate18RLRLRLLChecked : groupRows patchLate18RLRLRLLIn = patchLate18RLRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLRLLIn == patchLate18RLRLRLLOut) = true from by decide +kernel)

theorem patchLate18RLRLRLRChecked : groupRows patchLate18RLRLRLRIn = patchLate18RLRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLRLRIn == patchLate18RLRLRLROut) = true from by decide +kernel)

theorem patchLate18RLRLRLChecked : bin 655393831040 patchLate18RLRLRLIn = (patchLate18RLRLRLLIn, patchLate18RLRLRLRIn) :=
  beq_iff_eq.mp (show (bin 655393831040 patchLate18RLRLRLIn == (patchLate18RLRLRLLIn, patchLate18RLRLRLRIn)) = true from by decide +kernel)

theorem patchLate18RLRLRRLChecked : groupRows patchLate18RLRLRRLIn = patchLate18RLRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLRRLIn == patchLate18RLRLRRLOut) = true from by decide +kernel)

theorem patchLate18RLRLRRRLChecked : groupRows patchLate18RLRLRRRLIn = patchLate18RLRLRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLRRRLIn == patchLate18RLRLRRRLOut) = true from by decide +kernel)

theorem patchLate18RLRLRRRRChecked : groupRows patchLate18RLRLRRRRIn = patchLate18RLRLRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLRLRRRRIn == patchLate18RLRLRRRROut) = true from by decide +kernel)

theorem patchLate18RLRLRRRChecked : bin 655407466521 patchLate18RLRLRRRIn = (patchLate18RLRLRRRLIn, patchLate18RLRLRRRRIn) :=
  beq_iff_eq.mp (show (bin 655407466521 patchLate18RLRLRRRIn == (patchLate18RLRLRRRLIn, patchLate18RLRLRRRRIn)) = true from by decide +kernel)

theorem patchLate18RLRLRRChecked : bin 655407461177 patchLate18RLRLRRIn = (patchLate18RLRLRRLIn, patchLate18RLRLRRRIn) :=
  beq_iff_eq.mp (show (bin 655407461177 patchLate18RLRLRRIn == (patchLate18RLRLRRLIn, patchLate18RLRLRRRIn)) = true from by decide +kernel)

theorem patchLate18RLRLRChecked : bin 655394091552 patchLate18RLRLRIn = (patchLate18RLRLRLIn, patchLate18RLRLRRIn) :=
  beq_iff_eq.mp (show (bin 655394091552 patchLate18RLRLRIn == (patchLate18RLRLRLIn, patchLate18RLRLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
