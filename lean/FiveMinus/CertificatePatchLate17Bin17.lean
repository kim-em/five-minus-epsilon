module

public import FiveMinus.CertificatePatchLate17Data
public import FiveMinus.CertificatePatchLate17Bin17Cut00
public import FiveMinus.CertificatePatchLate17Bin17Cut16
public import FiveMinus.CertificatePatchLate17Bin17Cut32

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate17Checked : bin 654870589977 patchLate17In = (patchLate17LIn, patchLate17RIn) := by
  have h : patchLate17CutParts.map (bin 654870589977) = patchLate17SplitParts :=
    congrArg₂ List.cons patchLate17Cut0Eq (
    congrArg₂ List.cons patchLate17Cut1Eq (
    congrArg₂ List.cons patchLate17Cut2Eq (
    congrArg₂ List.cons patchLate17Cut3Eq (
    congrArg₂ List.cons patchLate17Cut4Eq (
    congrArg₂ List.cons patchLate17Cut5Eq (
    congrArg₂ List.cons patchLate17Cut6Eq (
    congrArg₂ List.cons patchLate17Cut7Eq (
    congrArg₂ List.cons patchLate17Cut8Eq (
    congrArg₂ List.cons patchLate17Cut9Eq (
    congrArg₂ List.cons patchLate17Cut10Eq (
    congrArg₂ List.cons patchLate17Cut11Eq (
    congrArg₂ List.cons patchLate17Cut12Eq (
    congrArg₂ List.cons patchLate17Cut13Eq (
    congrArg₂ List.cons patchLate17Cut14Eq (
    congrArg₂ List.cons patchLate17Cut15Eq (
    congrArg₂ List.cons patchLate17Cut16Eq (
    congrArg₂ List.cons patchLate17Cut17Eq (
    congrArg₂ List.cons patchLate17Cut18Eq (
    congrArg₂ List.cons patchLate17Cut19Eq (
    congrArg₂ List.cons patchLate17Cut20Eq (
    congrArg₂ List.cons patchLate17Cut21Eq (
    congrArg₂ List.cons patchLate17Cut22Eq (
    congrArg₂ List.cons patchLate17Cut23Eq (
    congrArg₂ List.cons patchLate17Cut24Eq (
    congrArg₂ List.cons patchLate17Cut25Eq (
    congrArg₂ List.cons patchLate17Cut26Eq (
    congrArg₂ List.cons patchLate17Cut27Eq (
    congrArg₂ List.cons patchLate17Cut28Eq (
    congrArg₂ List.cons patchLate17Cut29Eq (
    congrArg₂ List.cons patchLate17Cut30Eq (
    congrArg₂ List.cons patchLate17Cut31Eq (
    congrArg₂ List.cons patchLate17Cut32Eq (
    congrArg₂ List.cons patchLate17Cut33Eq (
    congrArg₂ List.cons patchLate17Cut34Eq (
    congrArg₂ List.cons patchLate17Cut35Eq (
    rfl))))))))))))))))))))))))))))))))))))
  rw [show patchLate17In = patchLate17CutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
