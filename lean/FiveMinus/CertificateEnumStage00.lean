module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput0_0.flatMap (·.extend 0)) = enumOutput0_0 :=
  beq_iff_eq.mp (show (enumInput0_0.flatMap (·.extend 0) == enumOutput0_0) = true from by decide +kernel)

private theorem enumJoin : enumNext0.flatten = enumStage1.flatten :=
  beq_iff_eq.mp (show (enumNext0.flatten == enumStage1.flatten) = true from by decide +kernel)

theorem enumStep0 : enumStage0.flatten.flatMap (·.extend 0) = enumStage1.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage0, enumNext0, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
