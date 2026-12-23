module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check small slices of a large coefficient partition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RCut16Eq : bin 618988917757243707053993985 patchLate19RCut16In = (patchLate19RCut16L, patchLate19RCut16R) :=
  beq_iff_eq.mp (show (bin 618988917757243707053993985 patchLate19RCut16In == (patchLate19RCut16L, patchLate19RCut16R)) = true from by decide +kernel)

end FiveMinus.Certificate
