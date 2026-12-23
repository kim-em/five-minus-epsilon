module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check small slices of a large coefficient partition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRCut16Eq : bin 659132356881 patchLate18RRCut16In = (patchLate18RRCut16L, patchLate18RRCut16R) :=
  beq_iff_eq.mp (show (bin 659132356881 patchLate18RRCut16In == (patchLate18RRCut16L, patchLate18RRCut16R)) = true from by decide +kernel)

theorem patchLate18RRCut17Eq : bin 659132356881 patchLate18RRCut17In = (patchLate18RRCut17L, patchLate18RRCut17R) :=
  beq_iff_eq.mp (show (bin 659132356881 patchLate18RRCut17In == (patchLate18RRCut17L, patchLate18RRCut17R)) = true from by decide +kernel)

end FiveMinus.Certificate
