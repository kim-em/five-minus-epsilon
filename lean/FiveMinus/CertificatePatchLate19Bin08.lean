module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RLLLLLChecked : groupRows patchLate19RLLLLLIn = patchLate19RLLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLLLLIn == patchLate19RLLLLLOut) = true from by decide +kernel)

theorem patchLate19RLLLLRLChecked : groupRows patchLate19RLLLLRLIn = patchLate19RLLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLLLRLIn == patchLate19RLLLLRLOut) = true from by decide +kernel)

theorem patchLate19RLLLLRRChecked : groupRows patchLate19RLLLLRRIn = patchLate19RLLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLLLRRIn == patchLate19RLLLLRROut) = true from by decide +kernel)

theorem patchLate19RLLLLRChecked : bin 18898113845570064905185 patchLate19RLLLLRIn = (patchLate19RLLLLRLIn, patchLate19RLLLLRRIn) :=
  beq_iff_eq.mp (show (bin 18898113845570064905185 patchLate19RLLLLRIn == (patchLate19RLLLLRLIn, patchLate19RLLLLRRIn)) = true from by decide +kernel)

theorem patchLate19RLLLLChecked : bin 18890077316569213333511 patchLate19RLLLLIn = (patchLate19RLLLLLIn, patchLate19RLLLLRIn) :=
  beq_iff_eq.mp (show (bin 18890077316569213333511 patchLate19RLLLLIn == (patchLate19RLLLLLIn, patchLate19RLLLLRIn)) = true from by decide +kernel)

theorem patchLate19RLLLRLChecked : groupRows patchLate19RLLLRLIn = patchLate19RLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLLRLIn == patchLate19RLLLRLOut) = true from by decide +kernel)

theorem patchLate19RLLLRRChecked : groupRows patchLate19RLLLRRIn = patchLate19RLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLLRRIn == patchLate19RLLLRROut) = true from by decide +kernel)

theorem patchLate19RLLLRChecked : bin 18898114550167905532157 patchLate19RLLLRIn = (patchLate19RLLLRLIn, patchLate19RLLLRRIn) :=
  beq_iff_eq.mp (show (bin 18898114550167905532157 patchLate19RLLLRIn == (patchLate19RLLLRLIn, patchLate19RLLLRRIn)) = true from by decide +kernel)

theorem patchLate19RLLLChecked : bin 18898113846480471095345 patchLate19RLLLIn = (patchLate19RLLLLIn, patchLate19RLLLRIn) :=
  beq_iff_eq.mp (show (bin 18898113846480471095345 patchLate19RLLLIn == (patchLate19RLLLLIn, patchLate19RLLLRIn)) = true from by decide +kernel)

theorem patchLate19RLLRLLChecked : groupRows patchLate19RLLRLLIn = patchLate19RLLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLRLLIn == patchLate19RLLRLLOut) = true from by decide +kernel)

theorem patchLate19RLLRLRChecked : groupRows patchLate19RLLRLRIn = patchLate19RLLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLRLRIn == patchLate19RLLRLROut) = true from by decide +kernel)

theorem patchLate19RLLRLChecked : bin 18898121308453678772225 patchLate19RLLRLIn = (patchLate19RLLRLLIn, patchLate19RLLRLRIn) :=
  beq_iff_eq.mp (show (bin 18898121308453678772225 patchLate19RLLRLIn == (patchLate19RLLRLLIn, patchLate19RLLRLRIn)) = true from by decide +kernel)

theorem patchLate19RLLRRLChecked : groupRows patchLate19RLLRRLIn = patchLate19RLLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLRRLIn == patchLate19RLLRRLOut) = true from by decide +kernel)

theorem patchLate19RLLRRRChecked : groupRows patchLate19RLLRRRIn = patchLate19RLLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLLRRRIn == patchLate19RLLRRROut) = true from by decide +kernel)

theorem patchLate19RLLRRChecked : bin 18922326150941588353025 patchLate19RLLRRIn = (patchLate19RLLRRLIn, patchLate19RLLRRRIn) :=
  beq_iff_eq.mp (show (bin 18922326150941588353025 patchLate19RLLRRIn == (patchLate19RLLRRLIn, patchLate19RLLRRRIn)) = true from by decide +kernel)

theorem patchLate19RLLRChecked : bin 18922325901043241840641 patchLate19RLLRIn = (patchLate19RLLRLIn, patchLate19RLLRRIn) :=
  beq_iff_eq.mp (show (bin 18922325901043241840641 patchLate19RLLRIn == (patchLate19RLLRLIn, patchLate19RLLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
