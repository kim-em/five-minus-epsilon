module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LLRLLChecked : bin 652835308560 patchLate18LLRLLIn = (patchLate18LLRLLLIn, patchLate18LLRLLRIn) :=
  beq_iff_eq.mp (show (bin 652835308560 patchLate18LLRLLIn == (patchLate18LLRLLLIn, patchLate18LLRLLRIn)) = true from by decide +kernel)

theorem patchLate18LLRLRLChecked : groupRows patchLate18LLRLRLIn = patchLate18LLRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRLRLIn == patchLate18LLRLRLOut) = true from by decide +kernel)

theorem patchLate18LLRLRRChecked : groupRows patchLate18LLRLRRIn = patchLate18LLRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRLRRIn == patchLate18LLRLRROut) = true from by decide +kernel)

theorem patchLate18LLRLRChecked : bin 652942260368 patchLate18LLRLRIn = (patchLate18LLRLRLIn, patchLate18LLRLRRIn) :=
  beq_iff_eq.mp (show (bin 652942260368 patchLate18LLRLRIn == (patchLate18LLRLRLIn, patchLate18LLRLRRIn)) = true from by decide +kernel)

theorem patchLate18LLRLChecked : bin 652843696656 patchLate18LLRLIn = (patchLate18LLRLLIn, patchLate18LLRLRIn) :=
  beq_iff_eq.mp (show (bin 652843696656 patchLate18LLRLIn == (patchLate18LLRLLIn, patchLate18LLRLRIn)) = true from by decide +kernel)

theorem patchLate18LLRRLLChecked : groupRows patchLate18LLRRLLIn = patchLate18LLRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRRLLIn == patchLate18LLRRLLOut) = true from by decide +kernel)

theorem patchLate18LLRRLRChecked : groupRows patchLate18LLRRLRIn = patchLate18LLRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRRLRIn == patchLate18LLRRLROut) = true from by decide +kernel)

theorem patchLate18LLRRLChecked : bin 652991541904 patchLate18LLRRLIn = (patchLate18LLRRLLIn, patchLate18LLRRLRIn) :=
  beq_iff_eq.mp (show (bin 652991541904 patchLate18LLRRLIn == (patchLate18LLRRLLIn, patchLate18LLRRLRIn)) = true from by decide +kernel)

theorem patchLate18LLRRRLChecked : groupRows patchLate18LLRRRLIn = patchLate18LLRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRRRLIn == patchLate18LLRRRLOut) = true from by decide +kernel)

theorem patchLate18LLRRRRChecked : groupRows patchLate18LLRRRRIn = patchLate18LLRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate18LLRRRRIn == patchLate18LLRRRROut) = true from by decide +kernel)

theorem patchLate18LLRRRChecked : bin 653125847313 patchLate18LLRRRIn = (patchLate18LLRRRLIn, patchLate18LLRRRRIn) :=
  beq_iff_eq.mp (show (bin 653125847313 patchLate18LLRRRIn == (patchLate18LLRRRLIn, patchLate18LLRRRRIn)) = true from by decide +kernel)

theorem patchLate18LLRRChecked : bin 652994976144 patchLate18LLRRIn = (patchLate18LLRRLIn, patchLate18LLRRRIn) :=
  beq_iff_eq.mp (show (bin 652994976144 patchLate18LLRRIn == (patchLate18LLRRLIn, patchLate18LLRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
