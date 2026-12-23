module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19MapEq32 : (patchStage19Part32.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map32 :=
  beq_iff_eq.mp (show ((patchStage19Part32.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map32) = true from by decide +kernel)

theorem patchLate19MapEq33 : (patchStage19Part33.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map33 :=
  beq_iff_eq.mp (show ((patchStage19Part33.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map33) = true from by decide +kernel)

theorem patchLate19MapEq34 : (patchStage19Part34.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map34 :=
  beq_iff_eq.mp (show ((patchStage19Part34.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map34) = true from by decide +kernel)

theorem patchLate19MapEq35 : (patchStage19Part35.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map35 :=
  beq_iff_eq.mp (show ((patchStage19Part35.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map35) = true from by decide +kernel)

theorem patchLate19MapEq36 : (patchStage19Part36.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map36 :=
  beq_iff_eq.mp (show ((patchStage19Part36.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map36) = true from by decide +kernel)

theorem patchLate19MapEq37 : (patchStage19Part37.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map37 :=
  beq_iff_eq.mp (show ((patchStage19Part37.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map37) = true from by decide +kernel)

theorem patchLate19MapEq38 : (patchStage19Part38.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map38 :=
  beq_iff_eq.mp (show ((patchStage19Part38.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map38) = true from by decide +kernel)

theorem patchLate19MapEq39 : (patchStage19Part39.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map39 :=
  beq_iff_eq.mp (show ((patchStage19Part39.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map39) = true from by decide +kernel)

theorem patchLate19MapEq40 : (patchStage19Part40.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map40 :=
  beq_iff_eq.mp (show ((patchStage19Part40.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map40) = true from by decide +kernel)

theorem patchLate19MapEq41 : (patchStage19Part41.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map41 :=
  beq_iff_eq.mp (show ((patchStage19Part41.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map41) = true from by decide +kernel)

theorem patchLate19MapEq42 : (patchStage19Part42.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map42 :=
  beq_iff_eq.mp (show ((patchStage19Part42.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map42) = true from by decide +kernel)

theorem patchLate19MapEq43 : (patchStage19Part43.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map43 :=
  beq_iff_eq.mp (show ((patchStage19Part43.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map43) = true from by decide +kernel)

theorem patchLate19MapEq44 : (patchStage19Part44.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map44 :=
  beq_iff_eq.mp (show ((patchStage19Part44.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map44) = true from by decide +kernel)

theorem patchLate19MapEq45 : (patchStage19Part45.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map45 :=
  beq_iff_eq.mp (show ((patchStage19Part45.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map45) = true from by decide +kernel)

theorem patchLate19MapEq46 : (patchStage19Part46.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map46 :=
  beq_iff_eq.mp (show ((patchStage19Part46.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map46) = true from by decide +kernel)

theorem patchLate19MapEq47 : (patchStage19Part47.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map47 :=
  beq_iff_eq.mp (show ((patchStage19Part47.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map47) = true from by decide +kernel)

end FiveMinus.Certificate
