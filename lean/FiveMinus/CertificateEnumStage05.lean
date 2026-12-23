module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput5_0.flatMap (·.extend 5)) = enumOutput5_0 :=
  beq_iff_eq.mp (show (enumInput5_0.flatMap (·.extend 5) == enumOutput5_0) = true from by decide +kernel)

private theorem enumJoin : enumNext5.flatten = enumStage6.flatten :=
  beq_iff_eq.mp (show (enumNext5.flatten == enumStage6.flatten) = true from by decide +kernel)

theorem enumStep5 : enumStage5.flatten.flatMap (·.extend 5) = enumStage6.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage5, enumNext5, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
