module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check small slices of a large coefficient partition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RCut32Eq : bin 657130599312 patchLate18RCut32In = (patchLate18RCut32L, patchLate18RCut32R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut32In == (patchLate18RCut32L, patchLate18RCut32R)) = true from by decide +kernel)

theorem patchLate18RCut33Eq : bin 657130599312 patchLate18RCut33In = (patchLate18RCut33L, patchLate18RCut33R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut33In == (patchLate18RCut33L, patchLate18RCut33R)) = true from by decide +kernel)

theorem patchLate18RCut34Eq : bin 657130599312 patchLate18RCut34In = (patchLate18RCut34L, patchLate18RCut34R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut34In == (patchLate18RCut34L, patchLate18RCut34R)) = true from by decide +kernel)

theorem patchLate18RCut35Eq : bin 657130599312 patchLate18RCut35In = (patchLate18RCut35L, patchLate18RCut35R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut35In == (patchLate18RCut35L, patchLate18RCut35R)) = true from by decide +kernel)

theorem patchLate18RCut36Eq : bin 657130599312 patchLate18RCut36In = (patchLate18RCut36L, patchLate18RCut36R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut36In == (patchLate18RCut36L, patchLate18RCut36R)) = true from by decide +kernel)

theorem patchLate18RCut37Eq : bin 657130599312 patchLate18RCut37In = (patchLate18RCut37L, patchLate18RCut37R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut37In == (patchLate18RCut37L, patchLate18RCut37R)) = true from by decide +kernel)

theorem patchLate18RCut38Eq : bin 657130599312 patchLate18RCut38In = (patchLate18RCut38L, patchLate18RCut38R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut38In == (patchLate18RCut38L, patchLate18RCut38R)) = true from by decide +kernel)

theorem patchLate18RCut39Eq : bin 657130599312 patchLate18RCut39In = (patchLate18RCut39L, patchLate18RCut39R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut39In == (patchLate18RCut39L, patchLate18RCut39R)) = true from by decide +kernel)

theorem patchLate18RCut40Eq : bin 657130599312 patchLate18RCut40In = (patchLate18RCut40L, patchLate18RCut40R) :=
  beq_iff_eq.mp (show (bin 657130599312 patchLate18RCut40In == (patchLate18RCut40L, patchLate18RCut40R)) = true from by decide +kernel)

end FiveMinus.Certificate
