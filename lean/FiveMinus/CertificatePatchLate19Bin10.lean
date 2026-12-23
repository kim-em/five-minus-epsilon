module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RLRRRChecked : groupRows patchLate19RLRRRIn = patchLate19RLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRRRIn == patchLate19RLRRROut) = true from by decide +kernel)

theorem patchLate19RLRRChecked : bin 618988909686793174805147679 patchLate19RLRRIn = (patchLate19RLRRLIn, patchLate19RLRRRIn) :=
  beq_iff_eq.mp (show (bin 618988909686793174805147679 patchLate19RLRRIn == (patchLate19RLRRLIn, patchLate19RLRRRIn)) = true from by decide +kernel)

theorem patchLate19RLRChecked : bin 18962684350173995364353 patchLate19RLRIn = (patchLate19RLRLIn, patchLate19RLRRIn) :=
  beq_iff_eq.mp (show (bin 18962684350173995364353 patchLate19RLRIn == (patchLate19RLRLIn, patchLate19RLRRIn)) = true from by decide +kernel)

theorem patchLate19RLChecked : bin 18922332660470225334273 patchLate19RLIn = (patchLate19RLLIn, patchLate19RLRIn) :=
  beq_iff_eq.mp (show (bin 18922332660470225334273 patchLate19RLIn == (patchLate19RLLIn, patchLate19RLRIn)) = true from by decide +kernel)

theorem patchLate19RRLLLLChecked : groupRows patchLate19RRLLLLIn = patchLate19RRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLLLLIn == patchLate19RRLLLLOut) = true from by decide +kernel)

end FiveMinus.Certificate
