module

public import FiveMinus.CertificatePatchLate18Data
public import FiveMinus.CertificatePatchLate18Bin10Cut00
public import FiveMinus.CertificatePatchLate18Bin10Cut16

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18LChecked : bin 653243287569 patchLate18LIn = (patchLate18LLIn, patchLate18LRIn) := by
  have h : patchLate18LCutParts.map (bin 653243287569) = patchLate18LSplitParts :=
    congrArg₂ List.cons patchLate18LCut0Eq (
    congrArg₂ List.cons patchLate18LCut1Eq (
    congrArg₂ List.cons patchLate18LCut2Eq (
    congrArg₂ List.cons patchLate18LCut3Eq (
    congrArg₂ List.cons patchLate18LCut4Eq (
    congrArg₂ List.cons patchLate18LCut5Eq (
    congrArg₂ List.cons patchLate18LCut6Eq (
    congrArg₂ List.cons patchLate18LCut7Eq (
    congrArg₂ List.cons patchLate18LCut8Eq (
    congrArg₂ List.cons patchLate18LCut9Eq (
    congrArg₂ List.cons patchLate18LCut10Eq (
    congrArg₂ List.cons patchLate18LCut11Eq (
    congrArg₂ List.cons patchLate18LCut12Eq (
    congrArg₂ List.cons patchLate18LCut13Eq (
    congrArg₂ List.cons patchLate18LCut14Eq (
    congrArg₂ List.cons patchLate18LCut15Eq (
    congrArg₂ List.cons patchLate18LCut16Eq (
    congrArg₂ List.cons patchLate18LCut17Eq (
    congrArg₂ List.cons patchLate18LCut18Eq (
    congrArg₂ List.cons patchLate18LCut19Eq (
    congrArg₂ List.cons patchLate18LCut20Eq (
    rfl)))))))))))))))))))))
  rw [show patchLate18LIn = patchLate18LCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
