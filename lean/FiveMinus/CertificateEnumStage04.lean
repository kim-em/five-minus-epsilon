module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput4_0.flatMap (·.extend 4)) = enumOutput4_0 :=
  beq_iff_eq.mp (show (enumInput4_0.flatMap (·.extend 4) == enumOutput4_0) = true from by decide +kernel)

private theorem enumJoin : enumNext4.flatten = enumStage5.flatten :=
  beq_iff_eq.mp (show (enumNext4.flatten == enumStage5.flatten) = true from by decide +kernel)

theorem enumStep4 : enumStage4.flatten.flatMap (·.extend 4) = enumStage5.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage4, enumNext4, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
