module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRLLLLChecked : groupRows patchLate18RRLLLLIn = patchLate18RRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLLLLIn == patchLate18RRLLLLOut) = true from by decide +kernel)

theorem patchLate18RRLLLRChecked : groupRows patchLate18RRLLLRIn = patchLate18RRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLLLRIn == patchLate18RRLLLROut) = true from by decide +kernel)

theorem patchLate18RRLLLChecked : bin 657236267536 patchLate18RRLLLIn = (patchLate18RRLLLLIn, patchLate18RRLLLRIn) :=
  beq_iff_eq.mp (show (bin 657236267536 patchLate18RRLLLIn == (patchLate18RRLLLLIn, patchLate18RRLLLRIn)) = true from by decide +kernel)

theorem patchLate18RRLLRLChecked : groupRows patchLate18RRLLRLIn = patchLate18RRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLLRLIn == patchLate18RRLLRLOut) = true from by decide +kernel)

theorem patchLate18RRLLRRChecked : groupRows patchLate18RRLLRRIn = patchLate18RRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLLRRIn == patchLate18RRLLRROut) = true from by decide +kernel)

theorem patchLate18RRLLRChecked : bin 657504965137 patchLate18RRLLRIn = (patchLate18RRLLRLIn, patchLate18RRLLRRIn) :=
  beq_iff_eq.mp (show (bin 657504965137 patchLate18RRLLRIn == (patchLate18RRLLRLIn, patchLate18RRLLRRIn)) = true from by decide +kernel)

theorem patchLate18RRLLChecked : bin 657286576528 patchLate18RRLLIn = (patchLate18RRLLLIn, patchLate18RRLLRIn) :=
  beq_iff_eq.mp (show (bin 657286576528 patchLate18RRLLIn == (patchLate18RRLLLIn, patchLate18RRLLRIn)) = true from by decide +kernel)

theorem patchLate18RRLRLLChecked : groupRows patchLate18RRLRLLIn = patchLate18RRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLRLLIn == patchLate18RRLRLLOut) = true from by decide +kernel)

theorem patchLate18RRLRLRChecked : groupRows patchLate18RRLRLRIn = patchLate18RRLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLRLRIn == patchLate18RRLRLROut) = true from by decide +kernel)

theorem patchLate18RRLRLChecked : bin 659115553305 patchLate18RRLRLIn = (patchLate18RRLRLLIn, patchLate18RRLRLRIn) :=
  beq_iff_eq.mp (show (bin 659115553305 patchLate18RRLRLIn == (patchLate18RRLRLLIn, patchLate18RRLRLRIn)) = true from by decide +kernel)

theorem patchLate18RRLRRLChecked : groupRows patchLate18RRLRRLIn = patchLate18RRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLRRLIn == patchLate18RRLRRLOut) = true from by decide +kernel)

theorem patchLate18RRLRRRChecked : groupRows patchLate18RRLRRRIn = patchLate18RRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRLRRRIn == patchLate18RRLRRROut) = true from by decide +kernel)

theorem patchLate18RRLRRChecked : bin 659132002857 patchLate18RRLRRIn = (patchLate18RRLRRLIn, patchLate18RRLRRRIn) :=
  beq_iff_eq.mp (show (bin 659132002857 patchLate18RRLRRIn == (patchLate18RRLRRLIn, patchLate18RRLRRRIn)) = true from by decide +kernel)

theorem patchLate18RRLRChecked : bin 659116429968 patchLate18RRLRIn = (patchLate18RRLRLIn, patchLate18RRLRRIn) :=
  beq_iff_eq.mp (show (bin 659116429968 patchLate18RRLRIn == (patchLate18RRLRLIn, patchLate18RRLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
