module

public import FiveMinus.CertificatePatchLate19Data
public import FiveMinus.CertificatePatchLate19Bin07Cut00

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19LChecked : bin 577463765272918023 patchLate19LIn = (patchLate19LLIn, patchLate19LRIn) := by
  have h : patchLate19LCutParts.map (bin 577463765272918023) = patchLate19LSplitParts :=
    congrArg₂ List.cons patchLate19LCut0Eq (
    congrArg₂ List.cons patchLate19LCut1Eq (
    congrArg₂ List.cons patchLate19LCut2Eq (
    congrArg₂ List.cons patchLate19LCut3Eq (
    congrArg₂ List.cons patchLate19LCut4Eq (
    congrArg₂ List.cons patchLate19LCut5Eq (
    congrArg₂ List.cons patchLate19LCut6Eq (
    congrArg₂ List.cons patchLate19LCut7Eq (
    congrArg₂ List.cons patchLate19LCut8Eq (
    congrArg₂ List.cons patchLate19LCut9Eq (
    congrArg₂ List.cons patchLate19LCut10Eq (
    congrArg₂ List.cons patchLate19LCut11Eq (
    congrArg₂ List.cons patchLate19LCut12Eq (
    congrArg₂ List.cons patchLate19LCut13Eq (
    congrArg₂ List.cons patchLate19LCut14Eq (
    rfl)))))))))))))))
  rw [show patchLate19LIn = patchLate19LCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
