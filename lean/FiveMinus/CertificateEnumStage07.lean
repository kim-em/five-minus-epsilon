module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput7_0.flatMap (·.extend 7)) = enumOutput7_0 :=
  beq_iff_eq.mp (show (enumInput7_0.flatMap (·.extend 7) == enumOutput7_0) = true from by decide +kernel)

private theorem enumJoin : enumNext7.flatten = enumStage8.flatten :=
  beq_iff_eq.mp (show (enumNext7.flatten == enumStage8.flatten) = true from by decide +kernel)

theorem enumStep7 : enumStage7.flatten.flatMap (·.extend 7) = enumStage8.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage7, enumNext7, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
