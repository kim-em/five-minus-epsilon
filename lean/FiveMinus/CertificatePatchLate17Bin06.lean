module

public import FiveMinus.CertificatePatchLate17Data
public import FiveMinus.CertificatePatchLate17Bin06Cut00

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17LChecked : bin 653121569809 patchLate17LIn = (patchLate17LLIn, patchLate17LRIn) := by
  have h : patchLate17LCutParts.map (bin 653121569809) = patchLate17LSplitParts :=
    congrArg₂ List.cons patchLate17LCut0Eq (
    congrArg₂ List.cons patchLate17LCut1Eq (
    congrArg₂ List.cons patchLate17LCut2Eq (
    congrArg₂ List.cons patchLate17LCut3Eq (
    congrArg₂ List.cons patchLate17LCut4Eq (
    congrArg₂ List.cons patchLate17LCut5Eq (
    congrArg₂ List.cons patchLate17LCut6Eq (
    congrArg₂ List.cons patchLate17LCut7Eq (
    congrArg₂ List.cons patchLate17LCut8Eq (
    congrArg₂ List.cons patchLate17LCut9Eq (
    congrArg₂ List.cons patchLate17LCut10Eq (
    congrArg₂ List.cons patchLate17LCut11Eq (
    congrArg₂ List.cons patchLate17LCut12Eq (
    congrArg₂ List.cons patchLate17LCut13Eq (
    congrArg₂ List.cons patchLate17LCut14Eq (
    congrArg₂ List.cons patchLate17LCut15Eq (
    rfl))))))))))))))))
  rw [show patchLate17LIn = patchLate17LCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
