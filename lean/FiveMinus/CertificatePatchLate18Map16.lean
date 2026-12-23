module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18MapEq16 : (patchStage18Part16.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map16 :=
  beq_iff_eq.mp (show ((patchStage18Part16.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map16) = true from by decide +kernel)

theorem patchLate18MapEq17 : (patchStage18Part17.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map17 :=
  beq_iff_eq.mp (show ((patchStage18Part17.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map17) = true from by decide +kernel)

theorem patchLate18MapEq18 : (patchStage18Part18.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map18 :=
  beq_iff_eq.mp (show ((patchStage18Part18.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map18) = true from by decide +kernel)

theorem patchLate18MapEq19 : (patchStage18Part19.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map19 :=
  beq_iff_eq.mp (show ((patchStage18Part19.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map19) = true from by decide +kernel)

theorem patchLate18MapEq20 : (patchStage18Part20.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map20 :=
  beq_iff_eq.mp (show ((patchStage18Part20.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map20) = true from by decide +kernel)

theorem patchLate18MapEq21 : (patchStage18Part21.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map21 :=
  beq_iff_eq.mp (show ((patchStage18Part21.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map21) = true from by decide +kernel)

theorem patchLate18MapEq22 : (patchStage18Part22.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map22 :=
  beq_iff_eq.mp (show ((patchStage18Part22.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map22) = true from by decide +kernel)

theorem patchLate18MapEq23 : (patchStage18Part23.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map23 :=
  beq_iff_eq.mp (show ((patchStage18Part23.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map23) = true from by decide +kernel)

theorem patchLate18MapEq24 : (patchStage18Part24.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map24 :=
  beq_iff_eq.mp (show ((patchStage18Part24.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map24) = true from by decide +kernel)

theorem patchLate18MapEq25 : (patchStage18Part25.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map25 :=
  beq_iff_eq.mp (show ((patchStage18Part25.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map25) = true from by decide +kernel)

theorem patchLate18MapEq26 : (patchStage18Part26.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map26 :=
  beq_iff_eq.mp (show ((patchStage18Part26.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map26) = true from by decide +kernel)

theorem patchLate18MapEq27 : (patchStage18Part27.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map27 :=
  beq_iff_eq.mp (show ((patchStage18Part27.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map27) = true from by decide +kernel)

theorem patchLate18MapEq28 : (patchStage18Part28.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map28 :=
  beq_iff_eq.mp (show ((patchStage18Part28.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map28) = true from by decide +kernel)

theorem patchLate18MapEq29 : (patchStage18Part29.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map29 :=
  beq_iff_eq.mp (show ((patchStage18Part29.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map29) = true from by decide +kernel)

theorem patchLate18MapEq30 : (patchStage18Part30.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map30 :=
  beq_iff_eq.mp (show ((patchStage18Part30.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map30) = true from by decide +kernel)

theorem patchLate18MapEq31 : (patchStage18Part31.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map31 :=
  beq_iff_eq.mp (show ((patchStage18Part31.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map31) = true from by decide +kernel)

end FiveMinus.Certificate
