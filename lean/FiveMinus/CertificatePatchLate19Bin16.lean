module

public import FiveMinus.CertificatePatchLate19Data
public import FiveMinus.CertificatePatchLate19Bin16Cut00
public import FiveMinus.CertificatePatchLate19Bin16Cut16

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate19Checked : bin 18890050295383764004927 patchLate19In = (patchLate19LIn, patchLate19RIn) := by
  have h : patchLate19CutParts.map (bin 18890050295383764004927) = patchLate19SplitParts :=
    congrArg₂ List.cons patchLate19Cut0Eq (
    congrArg₂ List.cons patchLate19Cut1Eq (
    congrArg₂ List.cons patchLate19Cut2Eq (
    congrArg₂ List.cons patchLate19Cut3Eq (
    congrArg₂ List.cons patchLate19Cut4Eq (
    congrArg₂ List.cons patchLate19Cut5Eq (
    congrArg₂ List.cons patchLate19Cut6Eq (
    congrArg₂ List.cons patchLate19Cut7Eq (
    congrArg₂ List.cons patchLate19Cut8Eq (
    congrArg₂ List.cons patchLate19Cut9Eq (
    congrArg₂ List.cons patchLate19Cut10Eq (
    congrArg₂ List.cons patchLate19Cut11Eq (
    congrArg₂ List.cons patchLate19Cut12Eq (
    congrArg₂ List.cons patchLate19Cut13Eq (
    congrArg₂ List.cons patchLate19Cut14Eq (
    congrArg₂ List.cons patchLate19Cut15Eq (
    congrArg₂ List.cons patchLate19Cut16Eq (
    congrArg₂ List.cons patchLate19Cut17Eq (
    congrArg₂ List.cons patchLate19Cut18Eq (
    congrArg₂ List.cons patchLate19Cut19Eq (
    congrArg₂ List.cons patchLate19Cut20Eq (
    congrArg₂ List.cons patchLate19Cut21Eq (
    congrArg₂ List.cons patchLate19Cut22Eq (
    congrArg₂ List.cons patchLate19Cut23Eq (
    congrArg₂ List.cons patchLate19Cut24Eq (
    congrArg₂ List.cons patchLate19Cut25Eq (
    congrArg₂ List.cons patchLate19Cut26Eq (
    congrArg₂ List.cons patchLate19Cut27Eq (
    congrArg₂ List.cons patchLate19Cut28Eq (
    congrArg₂ List.cons patchLate19Cut29Eq (
    congrArg₂ List.cons patchLate19Cut30Eq (
    congrArg₂ List.cons patchLate19Cut31Eq (
    rfl))))))))))))))))))))))))))))))))
  rw [show patchLate19In = patchLate19CutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
