module

public import FiveMinus.CertificatePatchLate18Data
public import FiveMinus.CertificatePatchLate18Bin21Cut00
public import FiveMinus.CertificatePatchLate18Bin21Cut16

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RLChecked : bin 655360280704 patchLate18RLIn = (patchLate18RLLIn, patchLate18RLRIn) := by
  have h : patchLate18RLCutParts.map (bin 655360280704) = patchLate18RLSplitParts :=
    congrArg₂ List.cons patchLate18RLCut0Eq (
    congrArg₂ List.cons patchLate18RLCut1Eq (
    congrArg₂ List.cons patchLate18RLCut2Eq (
    congrArg₂ List.cons patchLate18RLCut3Eq (
    congrArg₂ List.cons patchLate18RLCut4Eq (
    congrArg₂ List.cons patchLate18RLCut5Eq (
    congrArg₂ List.cons patchLate18RLCut6Eq (
    congrArg₂ List.cons patchLate18RLCut7Eq (
    congrArg₂ List.cons patchLate18RLCut8Eq (
    congrArg₂ List.cons patchLate18RLCut9Eq (
    congrArg₂ List.cons patchLate18RLCut10Eq (
    congrArg₂ List.cons patchLate18RLCut11Eq (
    congrArg₂ List.cons patchLate18RLCut12Eq (
    congrArg₂ List.cons patchLate18RLCut13Eq (
    congrArg₂ List.cons patchLate18RLCut14Eq (
    congrArg₂ List.cons patchLate18RLCut15Eq (
    congrArg₂ List.cons patchLate18RLCut16Eq (
    congrArg₂ List.cons patchLate18RLCut17Eq (
    congrArg₂ List.cons patchLate18RLCut18Eq (
    congrArg₂ List.cons patchLate18RLCut19Eq (
    congrArg₂ List.cons patchLate18RLCut20Eq (
    congrArg₂ List.cons patchLate18RLCut21Eq (
    congrArg₂ List.cons patchLate18RLCut22Eq (
    rfl)))))))))))))))))))))))
  rw [show patchLate18RLIn = patchLate18RLCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
