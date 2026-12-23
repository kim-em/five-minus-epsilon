module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram200_eq (m : MatchTable) :
    residualProgram200 m = (residualCodes200.map m.codeResidual).sum := by rfl

theorem residualProgram201_eq (m : MatchTable) :
    residualProgram201 m = (residualCodes201.map m.codeResidual).sum := by rfl

theorem residualProgram202_eq (m : MatchTable) :
    residualProgram202 m = (residualCodes202.map m.codeResidual).sum := by rfl

theorem residualProgram203_eq (m : MatchTable) :
    residualProgram203 m = (residualCodes203.map m.codeResidual).sum := by rfl

theorem residualProgram204_eq (m : MatchTable) :
    residualProgram204 m = (residualCodes204.map m.codeResidual).sum := by rfl

theorem residualProgram205_eq (m : MatchTable) :
    residualProgram205 m = (residualCodes205.map m.codeResidual).sum := by rfl

theorem residualProgram206_eq (m : MatchTable) :
    residualProgram206 m = (residualCodes206.map m.codeResidual).sum := by rfl

theorem residualProgram207_eq (m : MatchTable) :
    residualProgram207 m = (residualCodes207.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
