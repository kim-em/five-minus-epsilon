module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18MapEq0 : (patchStage18Part0.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map0 :=
  beq_iff_eq.mp (show ((patchStage18Part0.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map0) = true from by decide +kernel)

theorem patchLate18MapEq1 : (patchStage18Part1.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map1 :=
  beq_iff_eq.mp (show ((patchStage18Part1.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map1) = true from by decide +kernel)

theorem patchLate18MapEq2 : (patchStage18Part2.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map2 :=
  beq_iff_eq.mp (show ((patchStage18Part2.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map2) = true from by decide +kernel)

theorem patchLate18MapEq3 : (patchStage18Part3.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map3 :=
  beq_iff_eq.mp (show ((patchStage18Part3.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map3) = true from by decide +kernel)

theorem patchLate18MapEq4 : (patchStage18Part4.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map4 :=
  beq_iff_eq.mp (show ((patchStage18Part4.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map4) = true from by decide +kernel)

theorem patchLate18MapEq5 : (patchStage18Part5.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map5 :=
  beq_iff_eq.mp (show ((patchStage18Part5.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map5) = true from by decide +kernel)

theorem patchLate18MapEq6 : (patchStage18Part6.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map6 :=
  beq_iff_eq.mp (show ((patchStage18Part6.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map6) = true from by decide +kernel)

theorem patchLate18MapEq7 : (patchStage18Part7.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map7 :=
  beq_iff_eq.mp (show ((patchStage18Part7.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map7) = true from by decide +kernel)

theorem patchLate18MapEq8 : (patchStage18Part8.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map8 :=
  beq_iff_eq.mp (show ((patchStage18Part8.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map8) = true from by decide +kernel)

theorem patchLate18MapEq9 : (patchStage18Part9.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map9 :=
  beq_iff_eq.mp (show ((patchStage18Part9.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map9) = true from by decide +kernel)

theorem patchLate18MapEq10 : (patchStage18Part10.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map10 :=
  beq_iff_eq.mp (show ((patchStage18Part10.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map10) = true from by decide +kernel)

theorem patchLate18MapEq11 : (patchStage18Part11.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map11 :=
  beq_iff_eq.mp (show ((patchStage18Part11.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map11) = true from by decide +kernel)

theorem patchLate18MapEq12 : (patchStage18Part12.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map12 :=
  beq_iff_eq.mp (show ((patchStage18Part12.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map12) = true from by decide +kernel)

theorem patchLate18MapEq13 : (patchStage18Part13.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map13 :=
  beq_iff_eq.mp (show ((patchStage18Part13.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map13) = true from by decide +kernel)

theorem patchLate18MapEq14 : (patchStage18Part14.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map14 :=
  beq_iff_eq.mp (show ((patchStage18Part14.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map14) = true from by decide +kernel)

theorem patchLate18MapEq15 : (patchStage18Part15.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map15 :=
  beq_iff_eq.mp (show ((patchStage18Part15.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map15) = true from by decide +kernel)

end FiveMinus.Certificate
