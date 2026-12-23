module

public import FiveMinus.CertificatePatchLate18Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18MapEq48 : (patchStage18Part48.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map48 :=
  beq_iff_eq.mp (show ((patchStage18Part48.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map48) = true from by decide +kernel)

theorem patchLate18MapEq49 : (patchStage18Part49.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map49 :=
  beq_iff_eq.mp (show ((patchStage18Part49.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map49) = true from by decide +kernel)

theorem patchLate18MapEq50 : (patchStage18Part50.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map50 :=
  beq_iff_eq.mp (show ((patchStage18Part50.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map50) = true from by decide +kernel)

theorem patchLate18MapEq51 : (patchStage18Part51.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map51 :=
  beq_iff_eq.mp (show ((patchStage18Part51.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map51) = true from by decide +kernel)

theorem patchLate18MapEq52 : (patchStage18Part52.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map52 :=
  beq_iff_eq.mp (show ((patchStage18Part52.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map52) = true from by decide +kernel)

theorem patchLate18MapEq53 : (patchStage18Part53.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map53 :=
  beq_iff_eq.mp (show ((patchStage18Part53.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map53) = true from by decide +kernel)

theorem patchLate18MapEq54 : (patchStage18Part54.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map54 :=
  beq_iff_eq.mp (show ((patchStage18Part54.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map54) = true from by decide +kernel)

theorem patchLate18MapEq55 : (patchStage18Part55.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map55 :=
  beq_iff_eq.mp (show ((patchStage18Part55.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map55) = true from by decide +kernel)

theorem patchLate18MapEq56 : (patchStage18Part56.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map56 :=
  beq_iff_eq.mp (show ((patchStage18Part56.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map56) = true from by decide +kernel)

theorem patchLate18MapEq57 : (patchStage18Part57.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map57 :=
  beq_iff_eq.mp (show ((patchStage18Part57.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map57) = true from by decide +kernel)

theorem patchLate18MapEq58 : (patchStage18Part58.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map58 :=
  beq_iff_eq.mp (show ((patchStage18Part58.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map58) = true from by decide +kernel)

theorem patchLate18MapEq59 : (patchStage18Part59.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map59 :=
  beq_iff_eq.mp (show ((patchStage18Part59.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map59) = true from by decide +kernel)

theorem patchLate18MapEq60 : (patchStage18Part60.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) = patchLate18Map60 :=
  beq_iff_eq.mp (show ((patchStage18Part60.map (fun r : Row => (mergeLabels (7, 9) r.1, -r.2))) == patchLate18Map60) = true from by decide +kernel)

end FiveMinus.Certificate
