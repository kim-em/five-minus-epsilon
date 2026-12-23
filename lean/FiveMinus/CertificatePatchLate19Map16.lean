module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19MapEq16 : (patchStage19Part16.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map16 :=
  beq_iff_eq.mp (show ((patchStage19Part16.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map16) = true from by decide +kernel)

theorem patchLate19MapEq17 : (patchStage19Part17.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map17 :=
  beq_iff_eq.mp (show ((patchStage19Part17.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map17) = true from by decide +kernel)

theorem patchLate19MapEq18 : (patchStage19Part18.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map18 :=
  beq_iff_eq.mp (show ((patchStage19Part18.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map18) = true from by decide +kernel)

theorem patchLate19MapEq19 : (patchStage19Part19.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map19 :=
  beq_iff_eq.mp (show ((patchStage19Part19.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map19) = true from by decide +kernel)

theorem patchLate19MapEq20 : (patchStage19Part20.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map20 :=
  beq_iff_eq.mp (show ((patchStage19Part20.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map20) = true from by decide +kernel)

theorem patchLate19MapEq21 : (patchStage19Part21.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map21 :=
  beq_iff_eq.mp (show ((patchStage19Part21.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map21) = true from by decide +kernel)

theorem patchLate19MapEq22 : (patchStage19Part22.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map22 :=
  beq_iff_eq.mp (show ((patchStage19Part22.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map22) = true from by decide +kernel)

theorem patchLate19MapEq23 : (patchStage19Part23.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map23 :=
  beq_iff_eq.mp (show ((patchStage19Part23.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map23) = true from by decide +kernel)

theorem patchLate19MapEq24 : (patchStage19Part24.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map24 :=
  beq_iff_eq.mp (show ((patchStage19Part24.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map24) = true from by decide +kernel)

theorem patchLate19MapEq25 : (patchStage19Part25.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map25 :=
  beq_iff_eq.mp (show ((patchStage19Part25.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map25) = true from by decide +kernel)

theorem patchLate19MapEq26 : (patchStage19Part26.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map26 :=
  beq_iff_eq.mp (show ((patchStage19Part26.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map26) = true from by decide +kernel)

theorem patchLate19MapEq27 : (patchStage19Part27.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map27 :=
  beq_iff_eq.mp (show ((patchStage19Part27.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map27) = true from by decide +kernel)

theorem patchLate19MapEq28 : (patchStage19Part28.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map28 :=
  beq_iff_eq.mp (show ((patchStage19Part28.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map28) = true from by decide +kernel)

theorem patchLate19MapEq29 : (patchStage19Part29.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map29 :=
  beq_iff_eq.mp (show ((patchStage19Part29.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map29) = true from by decide +kernel)

theorem patchLate19MapEq30 : (patchStage19Part30.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map30 :=
  beq_iff_eq.mp (show ((patchStage19Part30.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map30) = true from by decide +kernel)

theorem patchLate19MapEq31 : (patchStage19Part31.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map31 :=
  beq_iff_eq.mp (show ((patchStage19Part31.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map31) = true from by decide +kernel)

end FiveMinus.Certificate
