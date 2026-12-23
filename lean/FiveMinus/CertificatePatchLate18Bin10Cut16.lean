module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check small slices of a large coefficient partition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LCut16Eq : bin 653243287569 patchLate18LCut16In = (patchLate18LCut16L, patchLate18LCut16R) :=
  beq_iff_eq.mp (show (bin 653243287569 patchLate18LCut16In == (patchLate18LCut16L, patchLate18LCut16R)) = true from by decide +kernel)

theorem patchLate18LCut17Eq : bin 653243287569 patchLate18LCut17In = (patchLate18LCut17L, patchLate18LCut17R) :=
  beq_iff_eq.mp (show (bin 653243287569 patchLate18LCut17In == (patchLate18LCut17L, patchLate18LCut17R)) = true from by decide +kernel)

theorem patchLate18LCut18Eq : bin 653243287569 patchLate18LCut18In = (patchLate18LCut18L, patchLate18LCut18R) :=
  beq_iff_eq.mp (show (bin 653243287569 patchLate18LCut18In == (patchLate18LCut18L, patchLate18LCut18R)) = true from by decide +kernel)

theorem patchLate18LCut19Eq : bin 653243287569 patchLate18LCut19In = (patchLate18LCut19L, patchLate18LCut19R) :=
  beq_iff_eq.mp (show (bin 653243287569 patchLate18LCut19In == (patchLate18LCut19L, patchLate18LCut19R)) = true from by decide +kernel)

theorem patchLate18LCut20Eq : bin 653243287569 patchLate18LCut20In = (patchLate18LCut20L, patchLate18LCut20R) :=
  beq_iff_eq.mp (show (bin 653243287569 patchLate18LCut20In == (patchLate18LCut20L, patchLate18LCut20R)) = true from by decide +kernel)

end FiveMinus.Certificate
