module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput10_0.flatMap (·.extend 10)) = enumOutput10_0 :=
  beq_iff_eq.mp (show (enumInput10_0.flatMap (·.extend 10) == enumOutput10_0) = true from by decide +kernel)

private theorem enumOut1 : (enumInput10_1.flatMap (·.extend 10)) = enumOutput10_1 :=
  beq_iff_eq.mp (show (enumInput10_1.flatMap (·.extend 10) == enumOutput10_1) = true from by decide +kernel)

private theorem enumOut2 : (enumInput10_2.flatMap (·.extend 10)) = enumOutput10_2 :=
  beq_iff_eq.mp (show (enumInput10_2.flatMap (·.extend 10) == enumOutput10_2) = true from by decide +kernel)

private theorem enumOut3 : (enumInput10_3.flatMap (·.extend 10)) = enumOutput10_3 :=
  beq_iff_eq.mp (show (enumInput10_3.flatMap (·.extend 10) == enumOutput10_3) = true from by decide +kernel)

private theorem enumOut4 : (enumInput10_4.flatMap (·.extend 10)) = enumOutput10_4 :=
  beq_iff_eq.mp (show (enumInput10_4.flatMap (·.extend 10) == enumOutput10_4) = true from by decide +kernel)

private theorem enumOut5 : (enumInput10_5.flatMap (·.extend 10)) = enumOutput10_5 :=
  beq_iff_eq.mp (show (enumInput10_5.flatMap (·.extend 10) == enumOutput10_5) = true from by decide +kernel)

private theorem enumOut6 : (enumInput10_6.flatMap (·.extend 10)) = enumOutput10_6 :=
  beq_iff_eq.mp (show (enumInput10_6.flatMap (·.extend 10) == enumOutput10_6) = true from by decide +kernel)

private theorem enumOut7 : (enumInput10_7.flatMap (·.extend 10)) = enumOutput10_7 :=
  beq_iff_eq.mp (show (enumInput10_7.flatMap (·.extend 10) == enumOutput10_7) = true from by decide +kernel)

private theorem enumOut8 : (enumInput10_8.flatMap (·.extend 10)) = enumOutput10_8 :=
  beq_iff_eq.mp (show (enumInput10_8.flatMap (·.extend 10) == enumOutput10_8) = true from by decide +kernel)

private theorem enumJoin : enumNext10.flatten = enumStage11.flatten :=
  beq_iff_eq.mp (show (enumNext10.flatten == enumStage11.flatten) = true from by decide +kernel)

theorem enumStep10 : enumStage10.flatten.flatMap (·.extend 10) = enumStage11.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage10, enumNext10, List.map_cons, List.map_nil,
    enumOut0, enumOut1, enumOut2, enumOut3, enumOut4, enumOut5, enumOut6,
    enumOut7, enumOut8,
    ]

end FiveMinus.Certificate
