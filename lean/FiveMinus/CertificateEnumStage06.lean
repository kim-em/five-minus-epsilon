module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput6_0.flatMap (·.extend 6)) = enumOutput6_0 :=
  beq_iff_eq.mp (show (enumInput6_0.flatMap (·.extend 6) == enumOutput6_0) = true from by decide +kernel)

private theorem enumJoin : enumNext6.flatten = enumStage7.flatten :=
  beq_iff_eq.mp (show (enumNext6.flatten == enumStage7.flatten) = true from by decide +kernel)

theorem enumStep6 : enumStage6.flatten.flatMap (·.extend 6) = enumStage7.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage6, enumNext6, List.map_cons, List.map_nil,
    enumOut0,
    ]

end FiveMinus.Certificate
