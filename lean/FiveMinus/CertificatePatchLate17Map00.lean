module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17MapEq0 : (patchStage17Part0.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map0 :=
  beq_iff_eq.mp (show ((patchStage17Part0.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map0) = true from by decide +kernel)

theorem patchLate17MapEq1 : (patchStage17Part1.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map1 :=
  beq_iff_eq.mp (show ((patchStage17Part1.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map1) = true from by decide +kernel)

theorem patchLate17MapEq2 : (patchStage17Part2.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map2 :=
  beq_iff_eq.mp (show ((patchStage17Part2.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map2) = true from by decide +kernel)

theorem patchLate17MapEq3 : (patchStage17Part3.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map3 :=
  beq_iff_eq.mp (show ((patchStage17Part3.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map3) = true from by decide +kernel)

theorem patchLate17MapEq4 : (patchStage17Part4.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map4 :=
  beq_iff_eq.mp (show ((patchStage17Part4.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map4) = true from by decide +kernel)

theorem patchLate17MapEq5 : (patchStage17Part5.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map5 :=
  beq_iff_eq.mp (show ((patchStage17Part5.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map5) = true from by decide +kernel)

theorem patchLate17MapEq6 : (patchStage17Part6.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map6 :=
  beq_iff_eq.mp (show ((patchStage17Part6.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map6) = true from by decide +kernel)

theorem patchLate17MapEq7 : (patchStage17Part7.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map7 :=
  beq_iff_eq.mp (show ((patchStage17Part7.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map7) = true from by decide +kernel)

theorem patchLate17MapEq8 : (patchStage17Part8.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map8 :=
  beq_iff_eq.mp (show ((patchStage17Part8.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map8) = true from by decide +kernel)

theorem patchLate17MapEq9 : (patchStage17Part9.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map9 :=
  beq_iff_eq.mp (show ((patchStage17Part9.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map9) = true from by decide +kernel)

theorem patchLate17MapEq10 : (patchStage17Part10.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map10 :=
  beq_iff_eq.mp (show ((patchStage17Part10.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map10) = true from by decide +kernel)

theorem patchLate17MapEq11 : (patchStage17Part11.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map11 :=
  beq_iff_eq.mp (show ((patchStage17Part11.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map11) = true from by decide +kernel)

theorem patchLate17MapEq12 : (patchStage17Part12.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map12 :=
  beq_iff_eq.mp (show ((patchStage17Part12.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map12) = true from by decide +kernel)

theorem patchLate17MapEq13 : (patchStage17Part13.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map13 :=
  beq_iff_eq.mp (show ((patchStage17Part13.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map13) = true from by decide +kernel)

theorem patchLate17MapEq14 : (patchStage17Part14.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map14 :=
  beq_iff_eq.mp (show ((patchStage17Part14.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map14) = true from by decide +kernel)

theorem patchLate17MapEq15 : (patchStage17Part15.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map15 :=
  beq_iff_eq.mp (show ((patchStage17Part15.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map15) = true from by decide +kernel)

end FiveMinus.Certificate
