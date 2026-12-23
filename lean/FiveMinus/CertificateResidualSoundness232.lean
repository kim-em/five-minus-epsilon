module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram232_eq (m : MatchTable) :
    residualProgram232 m = (residualCodes232.map m.codeResidual).sum := by rfl

theorem residualProgram233_eq (m : MatchTable) :
    residualProgram233 m = (residualCodes233.map m.codeResidual).sum := by rfl

theorem residualProgram234_eq (m : MatchTable) :
    residualProgram234 m = (residualCodes234.map m.codeResidual).sum := by rfl

theorem residualProgram235_eq (m : MatchTable) :
    residualProgram235 m = (residualCodes235.map m.codeResidual).sum := by rfl

theorem residualProgram236_eq (m : MatchTable) :
    residualProgram236 m = (residualCodes236.map m.codeResidual).sum := by rfl

theorem residualProgram237_eq (m : MatchTable) :
    residualProgram237 m = (residualCodes237.map m.codeResidual).sum := by rfl

theorem residualProgram238_eq (m : MatchTable) :
    residualProgram238 m = (residualCodes238.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
