module

public import FiveMinus.CertificatePatchLate18Data
public import FiveMinus.CertificatePatchLate18Bin31Cut00
public import FiveMinus.CertificatePatchLate18Bin31Cut16
public import FiveMinus.CertificatePatchLate18Bin31Cut32

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RChecked : bin 657130599312 patchLate18RIn = (patchLate18RLIn, patchLate18RRIn) := by
  have h : patchLate18RCutParts.map (bin 657130599312) = patchLate18RSplitParts :=
    congrArg₂ List.cons patchLate18RCut0Eq (
    congrArg₂ List.cons patchLate18RCut1Eq (
    congrArg₂ List.cons patchLate18RCut2Eq (
    congrArg₂ List.cons patchLate18RCut3Eq (
    congrArg₂ List.cons patchLate18RCut4Eq (
    congrArg₂ List.cons patchLate18RCut5Eq (
    congrArg₂ List.cons patchLate18RCut6Eq (
    congrArg₂ List.cons patchLate18RCut7Eq (
    congrArg₂ List.cons patchLate18RCut8Eq (
    congrArg₂ List.cons patchLate18RCut9Eq (
    congrArg₂ List.cons patchLate18RCut10Eq (
    congrArg₂ List.cons patchLate18RCut11Eq (
    congrArg₂ List.cons patchLate18RCut12Eq (
    congrArg₂ List.cons patchLate18RCut13Eq (
    congrArg₂ List.cons patchLate18RCut14Eq (
    congrArg₂ List.cons patchLate18RCut15Eq (
    congrArg₂ List.cons patchLate18RCut16Eq (
    congrArg₂ List.cons patchLate18RCut17Eq (
    congrArg₂ List.cons patchLate18RCut18Eq (
    congrArg₂ List.cons patchLate18RCut19Eq (
    congrArg₂ List.cons patchLate18RCut20Eq (
    congrArg₂ List.cons patchLate18RCut21Eq (
    congrArg₂ List.cons patchLate18RCut22Eq (
    congrArg₂ List.cons patchLate18RCut23Eq (
    congrArg₂ List.cons patchLate18RCut24Eq (
    congrArg₂ List.cons patchLate18RCut25Eq (
    congrArg₂ List.cons patchLate18RCut26Eq (
    congrArg₂ List.cons patchLate18RCut27Eq (
    congrArg₂ List.cons patchLate18RCut28Eq (
    congrArg₂ List.cons patchLate18RCut29Eq (
    congrArg₂ List.cons patchLate18RCut30Eq (
    congrArg₂ List.cons patchLate18RCut31Eq (
    congrArg₂ List.cons patchLate18RCut32Eq (
    congrArg₂ List.cons patchLate18RCut33Eq (
    congrArg₂ List.cons patchLate18RCut34Eq (
    congrArg₂ List.cons patchLate18RCut35Eq (
    congrArg₂ List.cons patchLate18RCut36Eq (
    congrArg₂ List.cons patchLate18RCut37Eq (
    congrArg₂ List.cons patchLate18RCut38Eq (
    congrArg₂ List.cons patchLate18RCut39Eq (
    congrArg₂ List.cons patchLate18RCut40Eq (
    rfl)))))))))))))))))))))))))))))))))))))))))
  rw [show patchLate18RIn = patchLate18RCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
