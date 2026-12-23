module

public import FiveMinus.CertificatePatchLate19Data

@[expose] public section

/-! Check a slice of label transformations. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19MapEq0 : (patchStage19Part0.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map0 :=
  beq_iff_eq.mp (show ((patchStage19Part0.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map0) = true from by decide +kernel)

theorem patchLate19MapEq1 : (patchStage19Part1.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map1 :=
  beq_iff_eq.mp (show ((patchStage19Part1.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map1) = true from by decide +kernel)

theorem patchLate19MapEq2 : (patchStage19Part2.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map2 :=
  beq_iff_eq.mp (show ((patchStage19Part2.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map2) = true from by decide +kernel)

theorem patchLate19MapEq3 : (patchStage19Part3.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map3 :=
  beq_iff_eq.mp (show ((patchStage19Part3.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map3) = true from by decide +kernel)

theorem patchLate19MapEq4 : (patchStage19Part4.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map4 :=
  beq_iff_eq.mp (show ((patchStage19Part4.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map4) = true from by decide +kernel)

theorem patchLate19MapEq5 : (patchStage19Part5.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map5 :=
  beq_iff_eq.mp (show ((patchStage19Part5.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map5) = true from by decide +kernel)

theorem patchLate19MapEq6 : (patchStage19Part6.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map6 :=
  beq_iff_eq.mp (show ((patchStage19Part6.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map6) = true from by decide +kernel)

theorem patchLate19MapEq7 : (patchStage19Part7.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map7 :=
  beq_iff_eq.mp (show ((patchStage19Part7.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map7) = true from by decide +kernel)

theorem patchLate19MapEq8 : (patchStage19Part8.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map8 :=
  beq_iff_eq.mp (show ((patchStage19Part8.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map8) = true from by decide +kernel)

theorem patchLate19MapEq9 : (patchStage19Part9.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map9 :=
  beq_iff_eq.mp (show ((patchStage19Part9.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map9) = true from by decide +kernel)

theorem patchLate19MapEq10 : (patchStage19Part10.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map10 :=
  beq_iff_eq.mp (show ((patchStage19Part10.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map10) = true from by decide +kernel)

theorem patchLate19MapEq11 : (patchStage19Part11.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map11 :=
  beq_iff_eq.mp (show ((patchStage19Part11.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map11) = true from by decide +kernel)

theorem patchLate19MapEq12 : (patchStage19Part12.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map12 :=
  beq_iff_eq.mp (show ((patchStage19Part12.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map12) = true from by decide +kernel)

theorem patchLate19MapEq13 : (patchStage19Part13.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map13 :=
  beq_iff_eq.mp (show ((patchStage19Part13.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map13) = true from by decide +kernel)

theorem patchLate19MapEq14 : (patchStage19Part14.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map14 :=
  beq_iff_eq.mp (show ((patchStage19Part14.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map14) = true from by decide +kernel)

theorem patchLate19MapEq15 : (patchStage19Part15.map (fun r : Row => (contactCode r.1, r.2))) = patchLate19Map15 :=
  beq_iff_eq.mp (show ((patchStage19Part15.map (fun r : Row => (contactCode r.1, r.2))) == patchLate19Map15) = true from by decide +kernel)

end FiveMinus.Certificate
