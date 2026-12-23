module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram168_eq (m : MatchTable) :
    residualProgram168 m = (residualCodes168.map m.codeResidual).sum := by rfl

theorem residualProgram169_eq (m : MatchTable) :
    residualProgram169 m = (residualCodes169.map m.codeResidual).sum := by rfl

theorem residualProgram170_eq (m : MatchTable) :
    residualProgram170 m = (residualCodes170.map m.codeResidual).sum := by rfl

theorem residualProgram171_eq (m : MatchTable) :
    residualProgram171 m = (residualCodes171.map m.codeResidual).sum := by rfl

theorem residualProgram172_eq (m : MatchTable) :
    residualProgram172 m = (residualCodes172.map m.codeResidual).sum := by rfl

theorem residualProgram173_eq (m : MatchTable) :
    residualProgram173 m = (residualCodes173.map m.codeResidual).sum := by rfl

theorem residualProgram174_eq (m : MatchTable) :
    residualProgram174 m = (residualCodes174.map m.codeResidual).sum := by rfl

theorem residualProgram175_eq (m : MatchTable) :
    residualProgram175 m = (residualCodes175.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
