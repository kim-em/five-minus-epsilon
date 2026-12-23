module

public import FiveMinus.CertificatePatchLate18Data
public import FiveMinus.CertificatePatchLate18Bin32Cut00
public import FiveMinus.CertificatePatchLate18Bin32Cut16
public import FiveMinus.CertificatePatchLate18Bin32Cut32
public import FiveMinus.CertificatePatchLate18Bin32Cut48

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18Checked : bin 654874788377 patchLate18In = (patchLate18LIn, patchLate18RIn) := by
  have h : patchLate18CutParts.map (bin 654874788377) = patchLate18SplitParts :=
    congrArg₂ List.cons patchLate18Cut0Eq (
    congrArg₂ List.cons patchLate18Cut1Eq (
    congrArg₂ List.cons patchLate18Cut2Eq (
    congrArg₂ List.cons patchLate18Cut3Eq (
    congrArg₂ List.cons patchLate18Cut4Eq (
    congrArg₂ List.cons patchLate18Cut5Eq (
    congrArg₂ List.cons patchLate18Cut6Eq (
    congrArg₂ List.cons patchLate18Cut7Eq (
    congrArg₂ List.cons patchLate18Cut8Eq (
    congrArg₂ List.cons patchLate18Cut9Eq (
    congrArg₂ List.cons patchLate18Cut10Eq (
    congrArg₂ List.cons patchLate18Cut11Eq (
    congrArg₂ List.cons patchLate18Cut12Eq (
    congrArg₂ List.cons patchLate18Cut13Eq (
    congrArg₂ List.cons patchLate18Cut14Eq (
    congrArg₂ List.cons patchLate18Cut15Eq (
    congrArg₂ List.cons patchLate18Cut16Eq (
    congrArg₂ List.cons patchLate18Cut17Eq (
    congrArg₂ List.cons patchLate18Cut18Eq (
    congrArg₂ List.cons patchLate18Cut19Eq (
    congrArg₂ List.cons patchLate18Cut20Eq (
    congrArg₂ List.cons patchLate18Cut21Eq (
    congrArg₂ List.cons patchLate18Cut22Eq (
    congrArg₂ List.cons patchLate18Cut23Eq (
    congrArg₂ List.cons patchLate18Cut24Eq (
    congrArg₂ List.cons patchLate18Cut25Eq (
    congrArg₂ List.cons patchLate18Cut26Eq (
    congrArg₂ List.cons patchLate18Cut27Eq (
    congrArg₂ List.cons patchLate18Cut28Eq (
    congrArg₂ List.cons patchLate18Cut29Eq (
    congrArg₂ List.cons patchLate18Cut30Eq (
    congrArg₂ List.cons patchLate18Cut31Eq (
    congrArg₂ List.cons patchLate18Cut32Eq (
    congrArg₂ List.cons patchLate18Cut33Eq (
    congrArg₂ List.cons patchLate18Cut34Eq (
    congrArg₂ List.cons patchLate18Cut35Eq (
    congrArg₂ List.cons patchLate18Cut36Eq (
    congrArg₂ List.cons patchLate18Cut37Eq (
    congrArg₂ List.cons patchLate18Cut38Eq (
    congrArg₂ List.cons patchLate18Cut39Eq (
    congrArg₂ List.cons patchLate18Cut40Eq (
    congrArg₂ List.cons patchLate18Cut41Eq (
    congrArg₂ List.cons patchLate18Cut42Eq (
    congrArg₂ List.cons patchLate18Cut43Eq (
    congrArg₂ List.cons patchLate18Cut44Eq (
    congrArg₂ List.cons patchLate18Cut45Eq (
    congrArg₂ List.cons patchLate18Cut46Eq (
    congrArg₂ List.cons patchLate18Cut47Eq (
    congrArg₂ List.cons patchLate18Cut48Eq (
    congrArg₂ List.cons patchLate18Cut49Eq (
    congrArg₂ List.cons patchLate18Cut50Eq (
    congrArg₂ List.cons patchLate18Cut51Eq (
    congrArg₂ List.cons patchLate18Cut52Eq (
    congrArg₂ List.cons patchLate18Cut53Eq (
    congrArg₂ List.cons patchLate18Cut54Eq (
    congrArg₂ List.cons patchLate18Cut55Eq (
    congrArg₂ List.cons patchLate18Cut56Eq (
    congrArg₂ List.cons patchLate18Cut57Eq (
    congrArg₂ List.cons patchLate18Cut58Eq (
    congrArg₂ List.cons patchLate18Cut59Eq (
    congrArg₂ List.cons patchLate18Cut60Eq (
    rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  rw [show patchLate18In = patchLate18CutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
