module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram72_eq (m : MatchTable) :
    residualProgram72 m = (residualCodes72.map m.codeResidual).sum := by rfl

theorem residualProgram73_eq (m : MatchTable) :
    residualProgram73 m = (residualCodes73.map m.codeResidual).sum := by rfl

theorem residualProgram74_eq (m : MatchTable) :
    residualProgram74 m = (residualCodes74.map m.codeResidual).sum := by rfl

theorem residualProgram75_eq (m : MatchTable) :
    residualProgram75 m = (residualCodes75.map m.codeResidual).sum := by rfl

theorem residualProgram76_eq (m : MatchTable) :
    residualProgram76 m = (residualCodes76.map m.codeResidual).sum := by rfl

theorem residualProgram77_eq (m : MatchTable) :
    residualProgram77 m = (residualCodes77.map m.codeResidual).sum := by rfl

theorem residualProgram78_eq (m : MatchTable) :
    residualProgram78 m = (residualCodes78.map m.codeResidual).sum := by rfl

theorem residualProgram79_eq (m : MatchTable) :
    residualProgram79 m = (residualCodes79.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
