module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput1_0.flatMap (·.extend 1)) = enumOutput1_0 :=
  beq_iff_eq.mp (show (enumInput1_0.flatMap (·.extend 1) == enumOutput1_0) = true from by decide +kernel)

private theorem enumJoin : enumNext1.flatten = enumStage2.flatten :=
  beq_iff_eq.mp (show (enumNext1.flatten == enumStage2.flatten) = true from by decide +kernel)

theorem enumStep1 : enumStage1.flatten.flatMap (·.extend 1) = enumStage2.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage1, enumNext1, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
