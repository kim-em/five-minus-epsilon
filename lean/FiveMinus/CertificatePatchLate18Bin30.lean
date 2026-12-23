module

public import FiveMinus.CertificatePatchLate18Data
public import FiveMinus.CertificatePatchLate18Bin30Cut00
public import FiveMinus.CertificatePatchLate18Bin30Cut16

@[expose] public section

/-! Check the contents and grouped coefficients of each interval. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem patchLate18RRChecked : bin 659132356881 patchLate18RRIn = (patchLate18RRLIn, patchLate18RRRIn) := by
  have h : patchLate18RRCutParts.map (bin 659132356881) = patchLate18RRSplitParts :=
    congrArg₂ List.cons patchLate18RRCut0Eq (
    congrArg₂ List.cons patchLate18RRCut1Eq (
    congrArg₂ List.cons patchLate18RRCut2Eq (
    congrArg₂ List.cons patchLate18RRCut3Eq (
    congrArg₂ List.cons patchLate18RRCut4Eq (
    congrArg₂ List.cons patchLate18RRCut5Eq (
    congrArg₂ List.cons patchLate18RRCut6Eq (
    congrArg₂ List.cons patchLate18RRCut7Eq (
    congrArg₂ List.cons patchLate18RRCut8Eq (
    congrArg₂ List.cons patchLate18RRCut9Eq (
    congrArg₂ List.cons patchLate18RRCut10Eq (
    congrArg₂ List.cons patchLate18RRCut11Eq (
    congrArg₂ List.cons patchLate18RRCut12Eq (
    congrArg₂ List.cons patchLate18RRCut13Eq (
    congrArg₂ List.cons patchLate18RRCut14Eq (
    congrArg₂ List.cons patchLate18RRCut15Eq (
    congrArg₂ List.cons patchLate18RRCut16Eq (
    congrArg₂ List.cons patchLate18RRCut17Eq (
    rfl))))))))))))))))))
  rw [show patchLate18RRIn = patchLate18RRCutParts.flatten from rfl, bin_flatten, h]
  rfl

end FiveMinus.Certificate
