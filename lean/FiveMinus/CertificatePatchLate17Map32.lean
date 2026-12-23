module

public import FiveMinus.CertificatePatchLate17Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17MapEq32 : (patchStage17Part32.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map32 :=
  beq_iff_eq.mp (show ((patchStage17Part32.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map32) = true from by decide +kernel)

theorem patchLate17MapEq33 : (patchStage17Part33.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map33 :=
  beq_iff_eq.mp (show ((patchStage17Part33.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map33) = true from by decide +kernel)

theorem patchLate17MapEq34 : (patchStage17Part34.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map34 :=
  beq_iff_eq.mp (show ((patchStage17Part34.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map34) = true from by decide +kernel)

theorem patchLate17MapEq35 : (patchStage17Part35.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) = patchLate17Map35 :=
  beq_iff_eq.mp (show ((patchStage17Part35.map (fun r : Row => (mergeLabels (7, 0) r.1, -r.2))) == patchLate17Map35) = true from by decide +kernel)

end FiveMinus.Certificate
