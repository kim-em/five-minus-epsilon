module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LLLLLLLChecked : groupRows patchLate19LLLLLLLIn = patchLate19LLLLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLLLLLIn == patchLate19LLLLLLLOut) = true from by decide +kernel)

theorem patchLate19LLLLLLRChecked : groupRows patchLate19LLLLLLRIn = patchLate19LLLLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLLLLRIn == patchLate19LLLLLLROut) = true from by decide +kernel)

theorem patchLate19LLLLLLChecked : bin 666925311 patchLate19LLLLLLIn = (patchLate19LLLLLLLIn, patchLate19LLLLLLRIn) :=
  beq_iff_eq.mp (show (bin 666925311 patchLate19LLLLLLIn == (patchLate19LLLLLLLIn, patchLate19LLLLLLRIn)) = true from by decide +kernel)

theorem patchLate19LLLLLRLChecked : groupRows patchLate19LLLLLRLIn = patchLate19LLLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLLLRLIn == patchLate19LLLLLRLOut) = true from by decide +kernel)

theorem patchLate19LLLLLRRChecked : groupRows patchLate19LLLLLRRIn = patchLate19LLLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLLLRRIn == patchLate19LLLLLRROut) = true from by decide +kernel)

theorem patchLate19LLLLLRChecked : bin 17592987185407 patchLate19LLLLLRIn = (patchLate19LLLLLRLIn, patchLate19LLLLLRRIn) :=
  beq_iff_eq.mp (show (bin 17592987185407 patchLate19LLLLLRIn == (patchLate19LLLLLRLIn, patchLate19LLLLLRRIn)) = true from by decide +kernel)

theorem patchLate19LLLLLChecked : bin 17592725012449 patchLate19LLLLLIn = (patchLate19LLLLLLIn, patchLate19LLLLLRIn) :=
  beq_iff_eq.mp (show (bin 17592725012449 patchLate19LLLLLIn == (patchLate19LLLLLLIn, patchLate19LLLLLRIn)) = true from by decide +kernel)

theorem patchLate19LLLLRLChecked : groupRows patchLate19LLLLRLIn = patchLate19LLLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLLRLIn == patchLate19LLLLRLOut) = true from by decide +kernel)

theorem patchLate19LLLLRRChecked : groupRows patchLate19LLLLRRIn = patchLate19LLLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLLRRIn == patchLate19LLLLRROut) = true from by decide +kernel)

theorem patchLate19LLLLRChecked : bin 17626142636033 patchLate19LLLLRIn = (patchLate19LLLLRLIn, patchLate19LLLLRRIn) :=
  beq_iff_eq.mp (show (bin 17626142636033 patchLate19LLLLRIn == (patchLate19LLLLRLIn, patchLate19LLLLRRIn)) = true from by decide +kernel)

theorem patchLate19LLLLChecked : bin 17600373225473 patchLate19LLLLIn = (patchLate19LLLLLIn, patchLate19LLLLRIn) :=
  beq_iff_eq.mp (show (bin 17600373225473 patchLate19LLLLIn == (patchLate19LLLLLIn, patchLate19LLLLRIn)) = true from by decide +kernel)

theorem patchLate19LLLRLLChecked : groupRows patchLate19LLLRLLIn = patchLate19LLLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLRLLIn == patchLate19LLLRLLOut) = true from by decide +kernel)

theorem patchLate19LLLRLRChecked : groupRows patchLate19LLLRLRIn = patchLate19LLLRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLRLRIn == patchLate19LLLRLROut) = true from by decide +kernel)

theorem patchLate19LLLRLChecked : bin 17850686140423 patchLate19LLLRLIn = (patchLate19LLLRLLIn, patchLate19LLLRLRIn) :=
  beq_iff_eq.mp (show (bin 17850686140423 patchLate19LLLRLIn == (patchLate19LLLRLLIn, patchLate19LLLRLRIn)) = true from by decide +kernel)

theorem patchLate19LLLRRLChecked : groupRows patchLate19LLLRRLIn = patchLate19LLLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLRRLIn == patchLate19LLLRRLOut) = true from by decide +kernel)

theorem patchLate19LLLRRRChecked : groupRows patchLate19LLLRRRIn = patchLate19LLLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19LLLRRRIn == patchLate19LLLRRROut) = true from by decide +kernel)

theorem patchLate19LLLRRChecked : bin 576478345026600957 patchLate19LLLRRIn = (patchLate19LLLRRLIn, patchLate19LLLRRRIn) :=
  beq_iff_eq.mp (show (bin 576478345026600957 patchLate19LLLRRIn == (patchLate19LLLRRLIn, patchLate19LLLRRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
