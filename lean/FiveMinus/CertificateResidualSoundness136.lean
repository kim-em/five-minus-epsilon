module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram136_eq (m : MatchTable) :
    residualProgram136 m = (residualCodes136.map m.codeResidual).sum := by rfl

theorem residualProgram137_eq (m : MatchTable) :
    residualProgram137 m = (residualCodes137.map m.codeResidual).sum := by rfl

theorem residualProgram138_eq (m : MatchTable) :
    residualProgram138 m = (residualCodes138.map m.codeResidual).sum := by rfl

theorem residualProgram139_eq (m : MatchTable) :
    residualProgram139 m = (residualCodes139.map m.codeResidual).sum := by rfl

theorem residualProgram140_eq (m : MatchTable) :
    residualProgram140 m = (residualCodes140.map m.codeResidual).sum := by rfl

theorem residualProgram141_eq (m : MatchTable) :
    residualProgram141 m = (residualCodes141.map m.codeResidual).sum := by rfl

theorem residualProgram142_eq (m : MatchTable) :
    residualProgram142 m = (residualCodes142.map m.codeResidual).sum := by rfl

theorem residualProgram143_eq (m : MatchTable) :
    residualProgram143 m = (residualCodes143.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
