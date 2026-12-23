module

public import FiveMinus.FlatPatchValidationEarly
public import FiveMinus.FlatPatchValidationLate
public import FiveMinus.FlatPatchValidationLast
public import FiveMinus.FlatPatchValidationContacts
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the verified component-state invariants on the actual signed tables. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768

def actualPatchStages : Fin 20 → List Row :=
  ![patchStage0, patchStage1, patchStage2, patchStage3, patchStage4, patchStage5, patchStage6, patchStage7, patchStage8, patchStage9, patchStage10, patchStage11, patchStage12, patchStage13, patchStage14, patchStage15, patchStage16, patchStage17, patchStage18, patchStage19]

theorem actualStage_labels (i : Fin 19) (r : Row) (h : r ∈ actualPatchStages i.castSucc) :
    LabelUpdate (patchEdgeAt i) r.1 := by
  fin_cases i
  · exact labelUpdate_checked patchLabelsChecked0 h
  · exact labelUpdate_checked patchLabelsChecked1 h
  · exact labelUpdate_checked patchLabelsChecked2 h
  · exact labelUpdate_checked patchLabelsChecked3 h
  · exact labelUpdate_checked patchLabelsChecked4 h
  · exact labelUpdate_checked patchLabelsChecked5 h
  · exact labelUpdate_checked patchLabelsChecked6 h
  · exact labelUpdate_checked patchLabelsChecked7 h
  · exact labelUpdate_checked patchLabelsChecked8 h
  · exact labelUpdate_checked patchLabelsChecked9 h
  · exact labelUpdate_checked patchLabelsChecked10 h
  · exact labelUpdate_checked patchLabelsChecked11 h
  · exact labelUpdate_checked patchLabelsChecked12 h
  · exact labelUpdate_checked patchLabelsChecked13 h
  · exact labelUpdate_checked patchLabelsChecked14 h
  · exact labelUpdate_checked patchLabelsChecked15 h
  · exact labelUpdate_checked patchLabelsChecked16 h
  · exact labelUpdate_checked patchLabelsChecked17 h
  · exact labelUpdate_checked patchLabelsChecked18 h

/-- Add the checked table replay to the semantic invariants. -/
def actualPatchTrace
    (hstep : ∀ (i : Fin 19) (f : ℕ → ℤ),
      evalRows f (edgeCases (patchEdgeAt i) (actualPatchStages i.castSucc)) =
        evalRows f (actualPatchStages i.succ))
    (hcontact : ∀ f : ℕ → ℤ, evalRows f (contactStep patchStage19) = evalRows f patchRows) : PatchStageTrace where
  stage := actualPatchStages
  start := rfl
  step := hstep
  label := actualStage_labels
  masks := fun _ h => contactMask_checked patchContactMasksChecked h
  contact := hcontact

end FiveMinus.Certificate
