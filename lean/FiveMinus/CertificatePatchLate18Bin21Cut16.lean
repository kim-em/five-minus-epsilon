module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check small slices of a large coefficient partition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLCut16Eq : bin 655360280704 patchLate18RLCut16In = (patchLate18RLCut16L, patchLate18RLCut16R) :=
  beq_iff_eq.mp (show (bin 655360280704 patchLate18RLCut16In == (patchLate18RLCut16L, patchLate18RLCut16R)) = true from by decide +kernel)

theorem patchLate18RLCut17Eq : bin 655360280704 patchLate18RLCut17In = (patchLate18RLCut17L, patchLate18RLCut17R) :=
  beq_iff_eq.mp (show (bin 655360280704 patchLate18RLCut17In == (patchLate18RLCut17L, patchLate18RLCut17R)) = true from by decide +kernel)

theorem patchLate18RLCut18Eq : bin 655360280704 patchLate18RLCut18In = (patchLate18RLCut18L, patchLate18RLCut18R) :=
  beq_iff_eq.mp (show (bin 655360280704 patchLate18RLCut18In == (patchLate18RLCut18L, patchLate18RLCut18R)) = true from by decide +kernel)

theorem patchLate18RLCut19Eq : bin 655360280704 patchLate18RLCut19In = (patchLate18RLCut19L, patchLate18RLCut19R) :=
  beq_iff_eq.mp (show (bin 655360280704 patchLate18RLCut19In == (patchLate18RLCut19L, patchLate18RLCut19R)) = true from by decide +kernel)

theorem patchLate18RLCut20Eq : bin 655360280704 patchLate18RLCut20In = (patchLate18RLCut20L, patchLate18RLCut20R) :=
  beq_iff_eq.mp (show (bin 655360280704 patchLate18RLCut20In == (patchLate18RLCut20L, patchLate18RLCut20R)) = true from by decide +kernel)

theorem patchLate18RLCut21Eq : bin 655360280704 patchLate18RLCut21In = (patchLate18RLCut21L, patchLate18RLCut21R) :=
  beq_iff_eq.mp (show (bin 655360280704 patchLate18RLCut21In == (patchLate18RLCut21L, patchLate18RLCut21R)) = true from by decide +kernel)

theorem patchLate18RLCut22Eq : bin 655360280704 patchLate18RLCut22In = (patchLate18RLCut22L, patchLate18RLCut22R) :=
  beq_iff_eq.mp (show (bin 655360280704 patchLate18RLCut22In == (patchLate18RLCut22L, patchLate18RLCut22R)) = true from by decide +kernel)

end FiveMinus.Certificate
