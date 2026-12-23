module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RRLChecked : bin 618988978891919283358560263 patchLate19RRLIn = (patchLate19RRLLIn, patchLate19RRLRIn) :=
  beq_iff_eq.mp (show (bin 618988978891919283358560263 patchLate19RRLIn == (patchLate19RRLLIn, patchLate19RRLRIn)) = true from by decide +kernel)

theorem patchLate19RRRLLLLChecked : groupRows patchLate19RRRLLLLIn = patchLate19RRRLLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRLLLLIn == patchLate19RRRLLLLOut) = true from by decide +kernel)

theorem patchLate19RRRLLLRChecked : groupRows patchLate19RRRLLLRIn = patchLate19RRRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRLLLRIn == patchLate19RRRLLLROut) = true from by decide +kernel)

theorem patchLate19RRRLLLChecked : bin 620046978064897689262256135 patchLate19RRRLLLIn = (patchLate19RRRLLLLIn, patchLate19RRRLLLRIn) :=
  beq_iff_eq.mp (show (bin 620046978064897689262256135 patchLate19RRRLLLIn == (patchLate19RRRLLLLIn, patchLate19RRRLLLRIn)) = true from by decide +kernel)

theorem patchLate19RRRLLRChecked : groupRows patchLate19RRRLLRIn = patchLate19RRRLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRLLRIn == patchLate19RRRLLROut) = true from by decide +kernel)

theorem patchLate19RRRLLChecked : bin 620160314858797710887120945 patchLate19RRRLLIn = (patchLate19RRRLLLIn, patchLate19RRRLLRIn) :=
  beq_iff_eq.mp (show (bin 620160314858797710887120945 patchLate19RRRLLIn == (patchLate19RRRLLLIn, patchLate19RRRLLRIn)) = true from by decide +kernel)

theorem patchLate19RRRLRChecked : groupRows patchLate19RRRLRIn = patchLate19RRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRLRIn == patchLate19RRRLROut) = true from by decide +kernel)

theorem patchLate19RRRLChecked : bin 20283028592569434841864646717441 patchLate19RRRLIn = (patchLate19RRRLLIn, patchLate19RRRLRIn) :=
  beq_iff_eq.mp (show (bin 20283028592569434841864646717441 patchLate19RRRLIn == (patchLate19RRRLLIn, patchLate19RRRLRIn)) = true from by decide +kernel)

theorem patchLate19RRRRLLChecked : groupRows patchLate19RRRRLLIn = patchLate19RRRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRRLLIn == patchLate19RRRRLLOut) = true from by decide +kernel)

theorem patchLate19RRRRLRLChecked : groupRows patchLate19RRRRLRLIn = patchLate19RRRRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRRLRLIn == patchLate19RRRRLRLOut) = true from by decide +kernel)

theorem patchLate19RRRRLRRChecked : groupRows patchLate19RRRRLRRIn = patchLate19RRRRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRRRLRRIn == patchLate19RRRRLRROut) = true from by decide +kernel)

theorem patchLate19RRRRLRChecked : bin 20283030406208370891929887469599 patchLate19RRRRLRIn = (patchLate19RRRRLRLIn, patchLate19RRRRLRRIn) :=
  beq_iff_eq.mp (show (bin 20283030406208370891929887469599 patchLate19RRRRLRIn == (patchLate19RRRRLRLIn, patchLate19RRRRLRRIn)) = true from by decide +kernel)

theorem patchLate19RRRRLChecked : bin 20283029650629733632786655080449 patchLate19RRRRLIn = (patchLate19RRRRLLIn, patchLate19RRRRLRIn) :=
  beq_iff_eq.mp (show (bin 20283029650629733632786655080449 patchLate19RRRRLIn == (patchLate19RRRRLLIn, patchLate19RRRRLRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
