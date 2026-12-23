module

public import FiveMinus.CertificatePatchLate17Data
public import FiveMinus.CertificatePatchLate17Bin16Cut00
public import FiveMinus.CertificatePatchLate17Bin16Cut16

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17RChecked : bin 657130275904 patchLate17RIn = (patchLate17RLIn, patchLate17RRIn) := by
  have h : patchLate17RCutParts.map (bin 657130275904) = patchLate17RSplitParts :=
    congrArg₂ List.cons patchLate17RCut0Eq (
    congrArg₂ List.cons patchLate17RCut1Eq (
    congrArg₂ List.cons patchLate17RCut2Eq (
    congrArg₂ List.cons patchLate17RCut3Eq (
    congrArg₂ List.cons patchLate17RCut4Eq (
    congrArg₂ List.cons patchLate17RCut5Eq (
    congrArg₂ List.cons patchLate17RCut6Eq (
    congrArg₂ List.cons patchLate17RCut7Eq (
    congrArg₂ List.cons patchLate17RCut8Eq (
    congrArg₂ List.cons patchLate17RCut9Eq (
    congrArg₂ List.cons patchLate17RCut10Eq (
    congrArg₂ List.cons patchLate17RCut11Eq (
    congrArg₂ List.cons patchLate17RCut12Eq (
    congrArg₂ List.cons patchLate17RCut13Eq (
    congrArg₂ List.cons patchLate17RCut14Eq (
    congrArg₂ List.cons patchLate17RCut15Eq (
    congrArg₂ List.cons patchLate17RCut16Eq (
    congrArg₂ List.cons patchLate17RCut17Eq (
    congrArg₂ List.cons patchLate17RCut18Eq (
    congrArg₂ List.cons patchLate17RCut19Eq (
    rfl))))))))))))))))))))
  rw [show patchLate17RIn = patchLate17RCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
