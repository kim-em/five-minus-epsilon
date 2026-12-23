module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput3_0.flatMap (·.extend 3)) = enumOutput3_0 :=
  beq_iff_eq.mp (show (enumInput3_0.flatMap (·.extend 3) == enumOutput3_0) = true from by decide +kernel)

private theorem enumJoin : enumNext3.flatten = enumStage4.flatten :=
  beq_iff_eq.mp (show (enumNext3.flatten == enumStage4.flatten) = true from by decide +kernel)

theorem enumStep3 : enumStage3.flatten.flatMap (·.extend 3) = enumStage4.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage3, enumNext3, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
