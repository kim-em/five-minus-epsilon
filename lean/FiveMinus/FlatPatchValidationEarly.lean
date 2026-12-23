module

public import FiveMinus.FlatPatchValidation

@[expose] public section

/-! Kernel checks for the semantic invariants of the supplied patch states. -/

namespace FiveMinus.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem patchLabelsChecked0 : patchStage0.all (labelUpdateCheck (8, 9)) = true := by
  decide +kernel

theorem patchLabelsChecked1 : patchStage1.all (labelUpdateCheck (0, 1)) = true := by
  decide +kernel

theorem patchLabelsChecked2 : patchStage2.all (labelUpdateCheck (0, 9)) = true := by
  decide +kernel

theorem patchLabelsChecked3 : patchStage3.all (labelUpdateCheck (1, 2)) = true := by
  decide +kernel

theorem patchLabelsChecked4 : patchStage4.all (labelUpdateCheck (1, 9)) = true := by
  decide +kernel

theorem patchLabelsChecked5 : patchStage5.all (labelUpdateCheck (2, 3)) = true := by
  decide +kernel

theorem patchLabelsChecked6 : patchStage6.all (labelUpdateCheck (2, 8)) = true := by
  decide +kernel

theorem patchLabelsChecked7 : patchStage7.all (labelUpdateCheck (2, 9)) = true := by
  decide +kernel

theorem patchLabelsChecked8 : patchStage8.all (labelUpdateCheck (3, 4)) = true := by
  decide +kernel

theorem patchLabelsChecked9 : patchStage9.all (labelUpdateCheck (3, 8)) = true := by
  unfold patchStage9
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem patchLabelsChecked10 : patchStage10.all (labelUpdateCheck (4, 5)) = true := by
  unfold patchStage10
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem patchLabelsChecked11 : patchStage11.all (labelUpdateCheck (4, 8)) = true := by
  unfold patchStage11
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem patchLabelsChecked12 : patchStage12.all (labelUpdateCheck (5, 6)) = true := by
  unfold patchStage12
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem patchLabelsChecked13 : patchStage13.all (labelUpdateCheck (5, 8)) = true := by
  unfold patchStage13
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem patchLabelsChecked14 : patchStage14.all (labelUpdateCheck (6, 7)) = true := by
  unfold patchStage14
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end FiveMinus.Certificate
