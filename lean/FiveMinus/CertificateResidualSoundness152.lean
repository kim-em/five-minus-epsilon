module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram152_eq (m : MatchTable) :
    residualProgram152 m = (residualCodes152.map m.codeResidual).sum := by rfl

theorem residualProgram153_eq (m : MatchTable) :
    residualProgram153 m = (residualCodes153.map m.codeResidual).sum := by rfl

theorem residualProgram154_eq (m : MatchTable) :
    residualProgram154 m = (residualCodes154.map m.codeResidual).sum := by rfl

theorem residualProgram155_eq (m : MatchTable) :
    residualProgram155 m = (residualCodes155.map m.codeResidual).sum := by rfl

theorem residualProgram156_eq (m : MatchTable) :
    residualProgram156 m = (residualCodes156.map m.codeResidual).sum := by rfl

theorem residualProgram157_eq (m : MatchTable) :
    residualProgram157 m = (residualCodes157.map m.codeResidual).sum := by rfl

theorem residualProgram158_eq (m : MatchTable) :
    residualProgram158 m = (residualCodes158.map m.codeResidual).sum := by rfl

theorem residualProgram159_eq (m : MatchTable) :
    residualProgram159 m = (residualCodes159.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
