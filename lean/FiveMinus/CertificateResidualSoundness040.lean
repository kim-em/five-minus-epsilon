module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram40_eq (m : MatchTable) :
    residualProgram40 m = (residualCodes40.map m.codeResidual).sum := by rfl

theorem residualProgram41_eq (m : MatchTable) :
    residualProgram41 m = (residualCodes41.map m.codeResidual).sum := by rfl

theorem residualProgram42_eq (m : MatchTable) :
    residualProgram42 m = (residualCodes42.map m.codeResidual).sum := by rfl

theorem residualProgram43_eq (m : MatchTable) :
    residualProgram43 m = (residualCodes43.map m.codeResidual).sum := by rfl

theorem residualProgram44_eq (m : MatchTable) :
    residualProgram44 m = (residualCodes44.map m.codeResidual).sum := by rfl

theorem residualProgram45_eq (m : MatchTable) :
    residualProgram45 m = (residualCodes45.map m.codeResidual).sum := by rfl

theorem residualProgram46_eq (m : MatchTable) :
    residualProgram46 m = (residualCodes46.map m.codeResidual).sum := by rfl

theorem residualProgram47_eq (m : MatchTable) :
    residualProgram47 m = (residualCodes47.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
