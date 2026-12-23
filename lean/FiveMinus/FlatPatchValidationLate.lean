module

public import FiveMinus.FlatPatchValidation

@[expose] public section

/-! Kernel checks for the semantic invariants of the supplied patch states. -/

namespace FiveMinus.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem patchLabelsChecked15 : patchStage15.all (labelUpdateCheck (6, 8)) = true := by
  unfold patchStage15
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem patchLabelsChecked16 : patchStage16.all (labelUpdateCheck (6, 9)) = true := by
  unfold patchStage16
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem patchLabelsChecked17 : patchStage17.all (labelUpdateCheck (7, 0)) = true := by
  unfold patchStage17
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end FiveMinus.Certificate
