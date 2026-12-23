module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput9_0.flatMap (·.extend 9)) = enumOutput9_0 :=
  beq_iff_eq.mp (show (enumInput9_0.flatMap (·.extend 9) == enumOutput9_0) = true from by decide +kernel)

private theorem enumOut1 : (enumInput9_1.flatMap (·.extend 9)) = enumOutput9_1 :=
  beq_iff_eq.mp (show (enumInput9_1.flatMap (·.extend 9) == enumOutput9_1) = true from by decide +kernel)

private theorem enumOut2 : (enumInput9_2.flatMap (·.extend 9)) = enumOutput9_2 :=
  beq_iff_eq.mp (show (enumInput9_2.flatMap (·.extend 9) == enumOutput9_2) = true from by decide +kernel)

private theorem enumOut3 : (enumInput9_3.flatMap (·.extend 9)) = enumOutput9_3 :=
  beq_iff_eq.mp (show (enumInput9_3.flatMap (·.extend 9) == enumOutput9_3) = true from by decide +kernel)

private theorem enumJoin : enumNext9.flatten = enumStage10.flatten :=
  beq_iff_eq.mp (show (enumNext9.flatten == enumStage10.flatten) = true from by decide +kernel)

theorem enumStep9 : enumStage9.flatten.flatMap (·.extend 9) = enumStage10.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage9, enumNext9, List.map_cons, List.map_nil,
    enumOut0, enumOut1, enumOut2, enumOut3,
    ]

end FiveMinus.Certificate
