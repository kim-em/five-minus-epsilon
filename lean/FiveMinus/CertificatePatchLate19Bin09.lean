module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RLLChecked : bin 18898114975266672505825 patchLate19RLLIn = (patchLate19RLLLIn, patchLate19RLLRIn) :=
  beq_iff_eq.mp (show (bin 18898114975266672505825 patchLate19RLLIn == (patchLate19RLLLIn, patchLate19RLLRIn)) = true from by decide +kernel)

theorem patchLate19RLRLLLChecked : groupRows patchLate19RLRLLLIn = patchLate19RLRLLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRLLLIn == patchLate19RLRLLLOut) = true from by decide +kernel)

theorem patchLate19RLRLLRLChecked : groupRows patchLate19RLRLLRLIn = patchLate19RLRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRLLRLIn == patchLate19RLRLLRLOut) = true from by decide +kernel)

theorem patchLate19RLRLLRRChecked : groupRows patchLate19RLRLLRRIn = patchLate19RLRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRLLRRIn == patchLate19RLRLLRROut) = true from by decide +kernel)

theorem patchLate19RLRLLRChecked : bin 18925790862026576261169 patchLate19RLRLLRIn = (patchLate19RLRLLRLIn, patchLate19RLRLLRRIn) :=
  beq_iff_eq.mp (show (bin 18925790862026576261169 patchLate19RLRLLRIn == (patchLate19RLRLLRLIn, patchLate19RLRLLRRIn)) = true from by decide +kernel)

theorem patchLate19RLRLLChecked : bin 18925784666381549074433 patchLate19RLRLLIn = (patchLate19RLRLLLIn, patchLate19RLRLLRIn) :=
  beq_iff_eq.mp (show (bin 18925784666381549074433 patchLate19RLRLLIn == (patchLate19RLRLLLIn, patchLate19RLRLLRIn)) = true from by decide +kernel)

theorem patchLate19RLRLRLChecked : groupRows patchLate19RLRLRLIn = patchLate19RLRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRLRLIn == patchLate19RLRLRLOut) = true from by decide +kernel)

theorem patchLate19RLRLRRChecked : groupRows patchLate19RLRLRRIn = patchLate19RLRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRLRRIn == patchLate19RLRLRROut) = true from by decide +kernel)

theorem patchLate19RLRLRChecked : bin 18945417548790340939783 patchLate19RLRLRIn = (patchLate19RLRLRLIn, patchLate19RLRLRRIn) :=
  beq_iff_eq.mp (show (bin 18945417548790340939783 patchLate19RLRLRIn == (patchLate19RLRLRLIn, patchLate19RLRLRRIn)) = true from by decide +kernel)

theorem patchLate19RLRLChecked : bin 18945390524306273892383 patchLate19RLRLIn = (patchLate19RLRLLIn, patchLate19RLRLRIn) :=
  beq_iff_eq.mp (show (bin 18945390524306273892383 patchLate19RLRLIn == (patchLate19RLRLLIn, patchLate19RLRLRIn)) = true from by decide +kernel)

theorem patchLate19RLRRLLChecked : groupRows patchLate19RLRRLLIn = patchLate19RLRRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRRLLIn == patchLate19RLRRLLOut) = true from by decide +kernel)

theorem patchLate19RLRRLRChecked : groupRows patchLate19RLRRLRIn = patchLate19RLRRLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RLRRLRIn == patchLate19RLRRLROut) = true from by decide +kernel)

theorem patchLate19RLRRLChecked : bin 618988909685346281859872769 patchLate19RLRRLIn = (patchLate19RLRRLLIn, patchLate19RLRRLRIn) :=
  beq_iff_eq.mp (show (bin 618988909685346281859872769 patchLate19RLRRLIn == (patchLate19RLRRLLIn, patchLate19RLRRLRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
