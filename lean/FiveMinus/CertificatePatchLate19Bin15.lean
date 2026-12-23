module

public import FiveMinus.CertificatePatchLate19Data
public import FiveMinus.CertificatePatchLate19Bin15Cut00
public import FiveMinus.CertificatePatchLate19Bin15Cut16

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19RChecked : bin 618988917757243707053993985 patchLate19RIn = (patchLate19RLIn, patchLate19RRIn) := by
  have h : patchLate19RCutParts.map (bin 618988917757243707053993985) = patchLate19RSplitParts :=
    congrArg₂ List.cons patchLate19RCut0Eq (
    congrArg₂ List.cons patchLate19RCut1Eq (
    congrArg₂ List.cons patchLate19RCut2Eq (
    congrArg₂ List.cons patchLate19RCut3Eq (
    congrArg₂ List.cons patchLate19RCut4Eq (
    congrArg₂ List.cons patchLate19RCut5Eq (
    congrArg₂ List.cons patchLate19RCut6Eq (
    congrArg₂ List.cons patchLate19RCut7Eq (
    congrArg₂ List.cons patchLate19RCut8Eq (
    congrArg₂ List.cons patchLate19RCut9Eq (
    congrArg₂ List.cons patchLate19RCut10Eq (
    congrArg₂ List.cons patchLate19RCut11Eq (
    congrArg₂ List.cons patchLate19RCut12Eq (
    congrArg₂ List.cons patchLate19RCut13Eq (
    congrArg₂ List.cons patchLate19RCut14Eq (
    congrArg₂ List.cons patchLate19RCut15Eq (
    congrArg₂ List.cons patchLate19RCut16Eq (
    rfl)))))))))))))))))
  rw [show patchLate19RIn = patchLate19RCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
