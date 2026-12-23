module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram8_eq (m : MatchTable) :
    residualProgram8 m = (residualCodes8.map m.codeResidual).sum := by rfl

theorem residualProgram9_eq (m : MatchTable) :
    residualProgram9 m = (residualCodes9.map m.codeResidual).sum := by rfl

theorem residualProgram10_eq (m : MatchTable) :
    residualProgram10 m = (residualCodes10.map m.codeResidual).sum := by rfl

theorem residualProgram11_eq (m : MatchTable) :
    residualProgram11 m = (residualCodes11.map m.codeResidual).sum := by rfl

theorem residualProgram12_eq (m : MatchTable) :
    residualProgram12 m = (residualCodes12.map m.codeResidual).sum := by rfl

theorem residualProgram13_eq (m : MatchTable) :
    residualProgram13 m = (residualCodes13.map m.codeResidual).sum := by rfl

theorem residualProgram14_eq (m : MatchTable) :
    residualProgram14 m = (residualCodes14.map m.codeResidual).sum := by rfl

theorem residualProgram15_eq (m : MatchTable) :
    residualProgram15 m = (residualCodes15.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
