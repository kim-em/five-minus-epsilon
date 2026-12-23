module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput8_0.flatMap (·.extend 8)) = enumOutput8_0 :=
  beq_iff_eq.mp (show (enumInput8_0.flatMap (·.extend 8) == enumOutput8_0) = true from by decide +kernel)

private theorem enumOut1 : (enumInput8_1.flatMap (·.extend 8)) = enumOutput8_1 :=
  beq_iff_eq.mp (show (enumInput8_1.flatMap (·.extend 8) == enumOutput8_1) = true from by decide +kernel)

private theorem enumJoin : enumNext8.flatten = enumStage9.flatten :=
  beq_iff_eq.mp (show (enumNext8.flatten == enumStage9.flatten) = true from by decide +kernel)

theorem enumStep8 : enumStage8.flatten.flatMap (·.extend 8) = enumStage9.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage8, enumNext8, List.map_cons, List.map_nil,
    enumOut0, enumOut1,
    ]

end FiveMinus.Certificate
