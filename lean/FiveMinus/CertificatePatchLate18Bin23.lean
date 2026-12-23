module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRLChecked : bin 658041811763 patchLate18RRLIn = (patchLate18RRLLIn, patchLate18RRLRIn) :=
  beq_iff_eq.mp (show (bin 658041811763 patchLate18RRLIn == (patchLate18RRLLIn, patchLate18RRLRIn)) = true from by decide +kernel)

theorem patchLate18RRRLLLChecked : groupRows patchLate18RRRLLLIn = patchLate18RRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRLLLIn == patchLate18RRRLLLOut) = true from by decide +kernel)

theorem patchLate18RRRLLRChecked : groupRows patchLate18RRRLLRIn = patchLate18RRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRLLRIn == patchLate18RRRLLROut) = true from by decide +kernel)

theorem patchLate18RRRLLChecked : bin 659134452240 patchLate18RRRLLIn = (patchLate18RRRLLLIn, patchLate18RRRLLRIn) :=
  beq_iff_eq.mp (show (bin 659134452240 patchLate18RRRLLIn == (patchLate18RRRLLLIn, patchLate18RRRLLRIn)) = true from by decide +kernel)

theorem patchLate18RRRLRLChecked : groupRows patchLate18RRRLRLIn = patchLate18RRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRLRLIn == patchLate18RRRLRLOut) = true from by decide +kernel)

theorem patchLate18RRRLRRLChecked : groupRows patchLate18RRRLRRLIn = patchLate18RRRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRLRRLIn == patchLate18RRRLRRLOut) = true from by decide +kernel)

theorem patchLate18RRRLRRRChecked : groupRows patchLate18RRRLRRRIn = patchLate18RRRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRLRRRIn == patchLate18RRRLRRROut) = true from by decide +kernel)

theorem patchLate18RRRLRRChecked : bin 659652096537 patchLate18RRRLRRIn = (patchLate18RRRLRRLIn, patchLate18RRRLRRRIn) :=
  beq_iff_eq.mp (show (bin 659652096537 patchLate18RRRLRRIn == (patchLate18RRRLRRLIn, patchLate18RRRLRRRIn)) = true from by decide +kernel)

theorem patchLate18RRRLRChecked : bin 659169755680 patchLate18RRRLRIn = (patchLate18RRRLRLIn, patchLate18RRRLRRIn) :=
  beq_iff_eq.mp (show (bin 659169755680 patchLate18RRRLRIn == (patchLate18RRRLRLIn, patchLate18RRRLRRIn)) = true from by decide +kernel)

theorem patchLate18RRRLChecked : bin 659165561924 patchLate18RRRLIn = (patchLate18RRRLLIn, patchLate18RRRLRIn) :=
  beq_iff_eq.mp (show (bin 659165561924 patchLate18RRRLIn == (patchLate18RRRLLIn, patchLate18RRRLRIn)) = true from by decide +kernel)

theorem patchLate18RRRRLLLChecked : groupRows patchLate18RRRRLLLIn = patchLate18RRRRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRLLLIn == patchLate18RRRRLLLOut) = true from by decide +kernel)

theorem patchLate18RRRRLLRChecked : groupRows patchLate18RRRRLLRIn = patchLate18RRRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18RRRRLLRIn == patchLate18RRRRLLROut) = true from by decide +kernel)

end FiveMinus.Certificate
