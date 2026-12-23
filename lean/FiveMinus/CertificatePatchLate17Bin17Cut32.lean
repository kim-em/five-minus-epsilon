module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check small slices of a large coefficient partition. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17Cut32Eq : bin 654870589977 patchLate17Cut32In = (patchLate17Cut32L, patchLate17Cut32R) :=
  beq_iff_eq.mp (show (bin 654870589977 patchLate17Cut32In == (patchLate17Cut32L, patchLate17Cut32R)) = true from by decide +kernel)

theorem patchLate17Cut33Eq : bin 654870589977 patchLate17Cut33In = (patchLate17Cut33L, patchLate17Cut33R) :=
  beq_iff_eq.mp (show (bin 654870589977 patchLate17Cut33In == (patchLate17Cut33L, patchLate17Cut33R)) = true from by decide +kernel)

theorem patchLate17Cut34Eq : bin 654870589977 patchLate17Cut34In = (patchLate17Cut34L, patchLate17Cut34R) :=
  beq_iff_eq.mp (show (bin 654870589977 patchLate17Cut34In == (patchLate17Cut34L, patchLate17Cut34R)) = true from by decide +kernel)

theorem patchLate17Cut35Eq : bin 654870589977 patchLate17Cut35In = (patchLate17Cut35L, patchLate17Cut35R) :=
  beq_iff_eq.mp (show (bin 654870589977 patchLate17Cut35In == (patchLate17Cut35L, patchLate17Cut35R)) = true from by decide +kernel)

end FiveMinus.Certificate
