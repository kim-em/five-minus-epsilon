module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check small slices of a large coefficient partition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RCut16Eq : bin 657130275904 patchLate17RCut16In = (patchLate17RCut16L, patchLate17RCut16R) :=
  beq_iff_eq.mp (show (bin 657130275904 patchLate17RCut16In == (patchLate17RCut16L, patchLate17RCut16R)) = true from by decide +kernel)

theorem patchLate17RCut17Eq : bin 657130275904 patchLate17RCut17In = (patchLate17RCut17L, patchLate17RCut17R) :=
  beq_iff_eq.mp (show (bin 657130275904 patchLate17RCut17In == (patchLate17RCut17L, patchLate17RCut17R)) = true from by decide +kernel)

theorem patchLate17RCut18Eq : bin 657130275904 patchLate17RCut18In = (patchLate17RCut18L, patchLate17RCut18R) :=
  beq_iff_eq.mp (show (bin 657130275904 patchLate17RCut18In == (patchLate17RCut18L, patchLate17RCut18R)) = true from by decide +kernel)

theorem patchLate17RCut19Eq : bin 657130275904 patchLate17RCut19In = (patchLate17RCut19L, patchLate17RCut19R) :=
  beq_iff_eq.mp (show (bin 657130275904 patchLate17RCut19In == (patchLate17RCut19L, patchLate17RCut19R)) = true from by decide +kernel)

end FiveMinus.Certificate
