module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput2_0.flatMap (·.extend 2)) = enumOutput2_0 :=
  beq_iff_eq.mp (show (enumInput2_0.flatMap (·.extend 2) == enumOutput2_0) = true from by decide +kernel)

private theorem enumJoin : enumNext2.flatten = enumStage3.flatten :=
  beq_iff_eq.mp (show (enumNext2.flatten == enumStage3.flatten) = true from by decide +kernel)

theorem enumStep2 : enumStage2.flatten.flatMap (·.extend 2) = enumStage3.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage2, enumNext2, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
