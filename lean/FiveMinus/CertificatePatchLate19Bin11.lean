module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RRLLLRChecked : groupRows patchLate19RRLLLRIn = patchLate19RRLLLROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLLLRIn == patchLate19RRLLLROut) = true from by decide +kernel)

theorem patchLate19RRLLLChecked : bin 618988917790457238910824449 patchLate19RRLLLIn = (patchLate19RRLLLLIn, patchLate19RRLLLRIn) :=
  beq_iff_eq.mp (show (bin 618988917790457238910824449 patchLate19RRLLLIn == (patchLate19RRLLLLIn, patchLate19RRLLLRIn)) = true from by decide +kernel)

theorem patchLate19RRLLRLChecked : groupRows patchLate19RRLLRLIn = patchLate19RRLLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLLRLIn == patchLate19RRLLRLOut) = true from by decide +kernel)

theorem patchLate19RRLLRRChecked : groupRows patchLate19RRLLRRIn = patchLate19RRLLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLLRRIn == patchLate19RRLLRROut) = true from by decide +kernel)

theorem patchLate19RRLLRChecked : bin 618988945433548865542844417 patchLate19RRLLRIn = (patchLate19RRLLRLIn, patchLate19RRLLRRIn) :=
  beq_iff_eq.mp (show (bin 618988945433548865542844417 patchLate19RRLLRIn == (patchLate19RRLLRLIn, patchLate19RRLLRRIn)) = true from by decide +kernel)

theorem patchLate19RRLLChecked : bin 618988941974787701744889863 patchLate19RRLLIn = (patchLate19RRLLLIn, patchLate19RRLLRIn) :=
  beq_iff_eq.mp (show (bin 618988941974787701744889863 patchLate19RRLLIn == (patchLate19RRLLLIn, patchLate19RRLLRIn)) = true from by decide +kernel)

theorem patchLate19RRLRLLChecked : groupRows patchLate19RRLRLLIn = patchLate19RRLRLLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLRLLIn == patchLate19RRLRLLOut) = true from by decide +kernel)

theorem patchLate19RRLRLRLChecked : groupRows patchLate19RRLRLRLIn = patchLate19RRLRLRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLRLRLIn == patchLate19RRLRLRLOut) = true from by decide +kernel)

theorem patchLate19RRLRLRRChecked : groupRows patchLate19RRLRLRRIn = patchLate19RRLRLRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLRLRRIn == patchLate19RRLRLRROut) = true from by decide +kernel)

theorem patchLate19RRLRLRChecked : bin 619253394497827938049749041 patchLate19RRLRLRIn = (patchLate19RRLRLRLIn, patchLate19RRLRLRRIn) :=
  beq_iff_eq.mp (show (bin 619253394497827938049749041 patchLate19RRLRLRIn == (patchLate19RRLRLRLIn, patchLate19RRLRLRRIn)) = true from by decide +kernel)

theorem patchLate19RRLRLChecked : bin 619253394491632602365063393 patchLate19RRLRLIn = (patchLate19RRLRLLIn, patchLate19RRLRLRIn) :=
  beq_iff_eq.mp (show (bin 619253394491632602365063393 patchLate19RRLRLIn == (patchLate19RRLRLLIn, patchLate19RRLRLRIn)) = true from by decide +kernel)

theorem patchLate19RRLRRLChecked : groupRows patchLate19RRLRRLIn = patchLate19RRLRRLOut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLRRLIn == patchLate19RRLRRLOut) = true from by decide +kernel)

theorem patchLate19RRLRRRChecked : groupRows patchLate19RRLRRRIn = patchLate19RRLRRROut :=
  beq_iff_eq.mp (show (groupRows patchLate19RRLRRRIn == patchLate19RRLRRROut) = true from by decide +kernel)

theorem patchLate19RRLRRChecked : bin 619253431414960224001355777 patchLate19RRLRRIn = (patchLate19RRLRRLIn, patchLate19RRLRRRIn) :=
  beq_iff_eq.mp (show (bin 619253431414960224001355777 patchLate19RRLRRIn == (patchLate19RRLRRLIn, patchLate19RRLRRRIn)) = true from by decide +kernel)

theorem patchLate19RRLRChecked : bin 619253394524849587324219393 patchLate19RRLRIn = (patchLate19RRLRLIn, patchLate19RRLRRIn) :=
  beq_iff_eq.mp (show (bin 619253394524849587324219393 patchLate19RRLRIn == (patchLate19RRLRLIn, patchLate19RRLRRIn)) = true from by decide +kernel)

end FiveMinus.Certificate
