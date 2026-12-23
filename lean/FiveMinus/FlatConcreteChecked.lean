module

public import FiveMinus.FlatConcreteRows
public import FiveMinus.FlatPatchTrace
public import FiveMinus.FlatValidity
public import FiveMinus.CertificatePatchChecked
public import FiveMinus.CertificateResidualChecked

@[expose] public section

/-! Assemble the checked computation into the flat-hole exclusion. -/

noncomputable section
namespace FiveMinus.Certificate

set_option maxRecDepth 32768 in
/-- The verified stage evaluations give the colouring trace of the actual wheel. -/
def checkedPatchTrace : PatchStageTrace := by
  refine actualPatchTrace ?_ ?_
  · intro i f
    fin_cases i
    · exact patchStage_step0_eval f
    · exact patchStage_step1_eval f
    · exact patchStage_step2_eval f
    · exact patchStage_step3_eval f
    · exact patchStage_step4_eval f
    · exact patchStage_step5_eval f
    · exact patchStage_step6_eval f
    · exact patchStage_step7_eval f
    · exact patchStage_step8_eval f
    · exact patchStage_step9_eval f
    · exact patchStage_step10_eval f
    · exact patchStage_step11_eval f
    · exact patchStage_step12_eval f
    · exact patchStage_step13_eval f
    · exact patchStage_step14_eval f
    · exact patchStage_step15_eval f
    · exact patchStage_step16_eval f
    · exact patchStage_step17_eval f
    · exact patchStage_step18_eval f
  · intro f
    simpa only [contactStep, evalRows_groupRows] using patchStage_contacts_eval f

end FiveMinus.Certificate

namespace FiveMinus.FlatHole

open Certificate SimpleGraph
open scoped Classical

universe u
variable {k l : ℕ} {H : SimpleGraph (Fin k)}
variable {V W : Type u} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {o : Outside H W} {d : Decomposition G o l}
variable {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {hs : d.original = ordinary s} {p : Piece s}

/-- The checked flat-certificate identity excludes the wheel in a critical piece. -/
theorem excluded (F : FlatHole o p) (w : d.Witness s hs p) (closed : ContractionClosed.{u})
    (size : Fintype.card W + p.order ≤ Fintype.card V) : False :=
  F.excluded_of_validated_tests w closed size checkedPatchTrace residualGroups_valid flatDrawnTests_valid

end FiveMinus.FlatHole
