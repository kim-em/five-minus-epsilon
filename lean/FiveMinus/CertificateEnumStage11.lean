module

public import FiveMinus.CertificateEnumData

@[expose] public section

/-! A checked extension step of the rim-word enumeration. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem enumOut0 : (enumInput11_0.flatMap (·.extend 11)) = enumOutput11_0 :=
  beq_iff_eq.mp (show (enumInput11_0.flatMap (·.extend 11) == enumOutput11_0) = true from by decide +kernel)

private theorem enumOut1 : (enumInput11_1.flatMap (·.extend 11)) = enumOutput11_1 :=
  beq_iff_eq.mp (show (enumInput11_1.flatMap (·.extend 11) == enumOutput11_1) = true from by decide +kernel)

private theorem enumOut2 : (enumInput11_2.flatMap (·.extend 11)) = enumOutput11_2 :=
  beq_iff_eq.mp (show (enumInput11_2.flatMap (·.extend 11) == enumOutput11_2) = true from by decide +kernel)

private theorem enumOut3 : (enumInput11_3.flatMap (·.extend 11)) = enumOutput11_3 :=
  beq_iff_eq.mp (show (enumInput11_3.flatMap (·.extend 11) == enumOutput11_3) = true from by decide +kernel)

private theorem enumOut4 : (enumInput11_4.flatMap (·.extend 11)) = enumOutput11_4 :=
  beq_iff_eq.mp (show (enumInput11_4.flatMap (·.extend 11) == enumOutput11_4) = true from by decide +kernel)

private theorem enumOut5 : (enumInput11_5.flatMap (·.extend 11)) = enumOutput11_5 :=
  beq_iff_eq.mp (show (enumInput11_5.flatMap (·.extend 11) == enumOutput11_5) = true from by decide +kernel)

private theorem enumOut6 : (enumInput11_6.flatMap (·.extend 11)) = enumOutput11_6 :=
  beq_iff_eq.mp (show (enumInput11_6.flatMap (·.extend 11) == enumOutput11_6) = true from by decide +kernel)

private theorem enumOut7 : (enumInput11_7.flatMap (·.extend 11)) = enumOutput11_7 :=
  beq_iff_eq.mp (show (enumInput11_7.flatMap (·.extend 11) == enumOutput11_7) = true from by decide +kernel)

private theorem enumOut8 : (enumInput11_8.flatMap (·.extend 11)) = enumOutput11_8 :=
  beq_iff_eq.mp (show (enumInput11_8.flatMap (·.extend 11) == enumOutput11_8) = true from by decide +kernel)

private theorem enumOut9 : (enumInput11_9.flatMap (·.extend 11)) = enumOutput11_9 :=
  beq_iff_eq.mp (show (enumInput11_9.flatMap (·.extend 11) == enumOutput11_9) = true from by decide +kernel)

private theorem enumOut10 : (enumInput11_10.flatMap (·.extend 11)) = enumOutput11_10 :=
  beq_iff_eq.mp (show (enumInput11_10.flatMap (·.extend 11) == enumOutput11_10) = true from by decide +kernel)

private theorem enumOut11 : (enumInput11_11.flatMap (·.extend 11)) = enumOutput11_11 :=
  beq_iff_eq.mp (show (enumInput11_11.flatMap (·.extend 11) == enumOutput11_11) = true from by decide +kernel)

private theorem enumOut12 : (enumInput11_12.flatMap (·.extend 11)) = enumOutput11_12 :=
  beq_iff_eq.mp (show (enumInput11_12.flatMap (·.extend 11) == enumOutput11_12) = true from by decide +kernel)

private theorem enumOut13 : (enumInput11_13.flatMap (·.extend 11)) = enumOutput11_13 :=
  beq_iff_eq.mp (show (enumInput11_13.flatMap (·.extend 11) == enumOutput11_13) = true from by decide +kernel)

private theorem enumOut14 : (enumInput11_14.flatMap (·.extend 11)) = enumOutput11_14 :=
  beq_iff_eq.mp (show (enumInput11_14.flatMap (·.extend 11) == enumOutput11_14) = true from by decide +kernel)

private theorem enumOut15 : (enumInput11_15.flatMap (·.extend 11)) = enumOutput11_15 :=
  beq_iff_eq.mp (show (enumInput11_15.flatMap (·.extend 11) == enumOutput11_15) = true from by decide +kernel)

private theorem enumOut16 : (enumInput11_16.flatMap (·.extend 11)) = enumOutput11_16 :=
  beq_iff_eq.mp (show (enumInput11_16.flatMap (·.extend 11) == enumOutput11_16) = true from by decide +kernel)

private theorem enumOut17 : (enumInput11_17.flatMap (·.extend 11)) = enumOutput11_17 :=
  beq_iff_eq.mp (show (enumInput11_17.flatMap (·.extend 11) == enumOutput11_17) = true from by decide +kernel)

private theorem enumOut18 : (enumInput11_18.flatMap (·.extend 11)) = enumOutput11_18 :=
  beq_iff_eq.mp (show (enumInput11_18.flatMap (·.extend 11) == enumOutput11_18) = true from by decide +kernel)

private theorem enumOut19 : (enumInput11_19.flatMap (·.extend 11)) = enumOutput11_19 :=
  beq_iff_eq.mp (show (enumInput11_19.flatMap (·.extend 11) == enumOutput11_19) = true from by decide +kernel)

private theorem enumOut20 : (enumInput11_20.flatMap (·.extend 11)) = enumOutput11_20 :=
  beq_iff_eq.mp (show (enumInput11_20.flatMap (·.extend 11) == enumOutput11_20) = true from by decide +kernel)

private theorem enumOut21 : (enumInput11_21.flatMap (·.extend 11)) = enumOutput11_21 :=
  beq_iff_eq.mp (show (enumInput11_21.flatMap (·.extend 11) == enumOutput11_21) = true from by decide +kernel)

private theorem enumOut22 : (enumInput11_22.flatMap (·.extend 11)) = enumOutput11_22 :=
  beq_iff_eq.mp (show (enumInput11_22.flatMap (·.extend 11) == enumOutput11_22) = true from by decide +kernel)

private theorem enumJoin : enumNext11.flatten = enumStage12.flatten :=
  beq_iff_eq.mp (show (enumNext11.flatten == enumStage12.flatten) = true from by decide +kernel)

theorem enumStep11 : enumStage11.flatten.flatMap (·.extend 11) = enumStage12.flatten := by
  rw [flatten_flatMap_eq, ← enumJoin]
  simp only [enumStage11, enumNext11, List.map_cons, List.map_nil,
    enumOut0, enumOut1, enumOut2, enumOut3, enumOut4, enumOut5, enumOut6,
    enumOut7, enumOut8, enumOut9, enumOut10, enumOut11, enumOut12, enumOut13,
    enumOut14, enumOut15, enumOut16, enumOut17, enumOut18, enumOut19, enumOut20,
    enumOut21, enumOut22,
    ]

end FiveMinus.Certificate
