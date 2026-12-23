module

public import FiveMinus.CertificatePatchLate18Data
public import FiveMinus.CertificatePatchLate18Bin20Cut00

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLRChecked : bin 655407487257 patchLate18RLRIn = (patchLate18RLRLIn, patchLate18RLRRIn) := by
  have h : patchLate18RLRCutParts.map (bin 655407487257) = patchLate18RLRSplitParts :=
    congrArg₂ List.cons patchLate18RLRCut0Eq (
    congrArg₂ List.cons patchLate18RLRCut1Eq (
    congrArg₂ List.cons patchLate18RLRCut2Eq (
    congrArg₂ List.cons patchLate18RLRCut3Eq (
    congrArg₂ List.cons patchLate18RLRCut4Eq (
    congrArg₂ List.cons patchLate18RLRCut5Eq (
    congrArg₂ List.cons patchLate18RLRCut6Eq (
    congrArg₂ List.cons patchLate18RLRCut7Eq (
    congrArg₂ List.cons patchLate18RLRCut8Eq (
    congrArg₂ List.cons patchLate18RLRCut9Eq (
    congrArg₂ List.cons patchLate18RLRCut10Eq (
    congrArg₂ List.cons patchLate18RLRCut11Eq (
    congrArg₂ List.cons patchLate18RLRCut12Eq (
    congrArg₂ List.cons patchLate18RLRCut13Eq (
    congrArg₂ List.cons patchLate18RLRCut14Eq (
    congrArg₂ List.cons patchLate18RLRCut15Eq (
    rfl))))))))))))))))
  rw [show patchLate18RLRIn = patchLate18RLRCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
