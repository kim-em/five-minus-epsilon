module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram192_eq (m : MatchTable) :
    residualProgram192 m = (residualCodes192.map m.codeResidual).sum := by rfl

theorem residualProgram193_eq (m : MatchTable) :
    residualProgram193 m = (residualCodes193.map m.codeResidual).sum := by rfl

theorem residualProgram194_eq (m : MatchTable) :
    residualProgram194 m = (residualCodes194.map m.codeResidual).sum := by rfl

theorem residualProgram195_eq (m : MatchTable) :
    residualProgram195 m = (residualCodes195.map m.codeResidual).sum := by rfl

theorem residualProgram196_eq (m : MatchTable) :
    residualProgram196 m = (residualCodes196.map m.codeResidual).sum := by rfl

theorem residualProgram197_eq (m : MatchTable) :
    residualProgram197 m = (residualCodes197.map m.codeResidual).sum := by rfl

theorem residualProgram198_eq (m : MatchTable) :
    residualProgram198 m = (residualCodes198.map m.codeResidual).sum := by rfl

theorem residualProgram199_eq (m : MatchTable) :
    residualProgram199 m = (residualCodes199.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
