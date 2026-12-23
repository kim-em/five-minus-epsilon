module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLLLLLChecked : groupRows patchLate18RLLLLLIn = patchLate18RLLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLLLLIn == patchLate18RLLLLLOut) = true from by decide +kernel)

theorem patchLate18RLLLLRChecked : groupRows patchLate18RLLLLRIn = patchLate18RLLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLLLRIn == patchLate18RLLLLROut) = true from by decide +kernel)

theorem patchLate18RLLLLChecked : bin 654875113753 patchLate18RLLLLIn = (patchLate18RLLLLLIn, patchLate18RLLLLRIn) :=
  beq_iff_eq.mp (show (bin 654875113753 patchLate18RLLLLIn == (patchLate18RLLLLLIn, patchLate18RLLLLRIn)) = true from by decide +kernel)

theorem patchLate18RLLLRLChecked : groupRows patchLate18RLLLRLIn = patchLate18RLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLLRLIn == patchLate18RLLLRLOut) = true from by decide +kernel)

theorem patchLate18RLLLRRChecked : groupRows patchLate18RLLLRRIn = patchLate18RLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLLRRIn == patchLate18RLLLRROut) = true from by decide +kernel)

theorem patchLate18RLLLRChecked : bin 655122530969 patchLate18RLLLRIn = (patchLate18RLLLRLIn, patchLate18RLLLRRIn) :=
  beq_iff_eq.mp (show (bin 655122530969 patchLate18RLLLRIn == (patchLate18RLLLRLIn, patchLate18RLLLRRIn)) = true from by decide +kernel)

theorem patchLate18RLLLChecked : bin 655122270336 patchLate18RLLLIn = (patchLate18RLLLLIn, patchLate18RLLLRIn) :=
  beq_iff_eq.mp (show (bin 655122270336 patchLate18RLLLIn == (patchLate18RLLLLIn, patchLate18RLLLRIn)) = true from by decide +kernel)

theorem patchLate18RLLRLLLChecked : groupRows patchLate18RLLRLLLIn = patchLate18RLLRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRLLLIn == patchLate18RLLRLLLOut) = true from by decide +kernel)

theorem patchLate18RLLRLLRChecked : groupRows patchLate18RLLRLLRIn = patchLate18RLLRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRLLRIn == patchLate18RLLRLLROut) = true from by decide +kernel)

theorem patchLate18RLLRLLChecked : bin 655357130905 patchLate18RLLRLLIn = (patchLate18RLLRLLLIn, patchLate18RLLRLLRIn) :=
  beq_iff_eq.mp (show (bin 655357130905 patchLate18RLLRLLIn == (patchLate18RLLRLLLIn, patchLate18RLLRLLRIn)) = true from by decide +kernel)

theorem patchLate18RLLRLRLChecked : groupRows patchLate18RLLRLRLIn = patchLate18RLLRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRLRLIn == patchLate18RLLRLRLOut) = true from by decide +kernel)

theorem patchLate18RLLRLRRChecked : groupRows patchLate18RLLRLRRIn = patchLate18RLLRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRLRRIn == patchLate18RLLRLRROut) = true from by decide +kernel)

theorem patchLate18RLLRLRChecked : bin 655357217040 patchLate18RLLRLRIn = (patchLate18RLLRLRLIn, patchLate18RLLRLRRIn) :=
  beq_iff_eq.mp (show (bin 655357217040 patchLate18RLLRLRIn == (patchLate18RLLRLRLIn, patchLate18RLLRLRRIn)) = true from by decide +kernel)

theorem patchLate18RLLRLChecked : bin 655357194905 patchLate18RLLRLIn = (patchLate18RLLRLLIn, patchLate18RLLRLRIn) :=
  beq_iff_eq.mp (show (bin 655357194905 patchLate18RLLRLIn == (patchLate18RLLRLLIn, patchLate18RLLRLRIn)) = true from by decide +kernel)

theorem patchLate18RLLRRLLChecked : groupRows patchLate18RLLRRLLIn = patchLate18RLLRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RLLRRLLIn == patchLate18RLLRRLLOut) = true from by decide +kernel)

end FiveMinus.Certificate
