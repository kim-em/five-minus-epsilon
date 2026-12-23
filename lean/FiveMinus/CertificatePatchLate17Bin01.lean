module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17LLLChecked : bin 292130407488 patchLate17LLLIn = (patchLate17LLLLIn, patchLate17LLLRIn) :=
  beq_iff_eq.mp (show (bin 292130407488 patchLate17LLLIn == (patchLate17LLLLIn, patchLate17LLLRIn)) = true from by decide +kernel)

theorem patchLate17LLRLLLChecked : groupRows patchLate17LLRLLLIn = patchLate17LLRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRLLLIn == patchLate17LLRLLLOut) = true from by decide +kernel)

theorem patchLate17LLRLLRChecked : groupRows patchLate17LLRLLRIn = patchLate17LLRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRLLRIn == patchLate17LLRLLROut) = true from by decide +kernel)

theorem patchLate17LLRLLChecked : bin 623061053713 patchLate17LLRLLIn = (patchLate17LLRLLLIn, patchLate17LLRLLRIn) :=
  beq_iff_eq.mp (show (bin 623061053713 patchLate17LLRLLIn == (patchLate17LLRLLLIn, patchLate17LLRLLRIn)) = true from by decide +kernel)

theorem patchLate17LLRLRLChecked : groupRows patchLate17LLRLRLIn = patchLate17LLRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRLRLIn == patchLate17LLRLRLOut) = true from by decide +kernel)

theorem patchLate17LLRLRRChecked : groupRows patchLate17LLRLRRIn = patchLate17LLRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRLRRIn == patchLate17LLRLRROut) = true from by decide +kernel)

theorem patchLate17LLRLRChecked : bin 652843956624 patchLate17LLRLRIn = (patchLate17LLRLRLIn, patchLate17LLRLRRIn) :=
  beq_iff_eq.mp (show (bin 652843956624 patchLate17LLRLRIn == (patchLate17LLRLRLIn, patchLate17LLRLRRIn)) = true from by decide +kernel)

theorem patchLate17LLRLChecked : bin 652840548368 patchLate17LLRLIn = (patchLate17LLRLLIn, patchLate17LLRLRIn) :=
  beq_iff_eq.mp (show (bin 652840548368 patchLate17LLRLIn == (patchLate17LLRLLIn, patchLate17LLRLRIn)) = true from by decide +kernel)

theorem patchLate17LLRRLLChecked : groupRows patchLate17LLRRLLIn = patchLate17LLRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRRLLIn == patchLate17LLRRLLOut) = true from by decide +kernel)

theorem patchLate17LLRRLRChecked : groupRows patchLate17LLRRLRIn = patchLate17LLRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRRLRIn == patchLate17LLRRLROut) = true from by decide +kernel)

theorem patchLate17LLRRLChecked : bin 652974766352 patchLate17LLRRLIn = (patchLate17LLRRLLIn, patchLate17LLRRLRIn) :=
  beq_iff_eq.mp (show (bin 652974766352 patchLate17LLRRLIn == (patchLate17LLRRLLIn, patchLate17LLRRLRIn)) = true from by decide +kernel)

theorem patchLate17LLRRRLChecked : groupRows patchLate17LLRRRLIn = patchLate17LLRRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRRRLIn == patchLate17LLRRRLOut) = true from by decide +kernel)

theorem patchLate17LLRRRRChecked : groupRows patchLate17LLRRRRIn = patchLate17LLRRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate17LLRRRRIn == patchLate17LLRRRROut) = true from by decide +kernel)

theorem patchLate17LLRRRChecked : bin 652994709776 patchLate17LLRRRIn = (patchLate17LLRRRLIn, patchLate17LLRRRRIn) :=
  beq_iff_eq.mp (show (bin 652994709776 patchLate17LLRRRIn == (patchLate17LLRRRLIn, patchLate17LLRRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
