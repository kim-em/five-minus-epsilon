module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram216_eq (m : MatchTable) :
    residualProgram216 m = (residualCodes216.map m.codeResidual).sum := by rfl

theorem residualProgram217_eq (m : MatchTable) :
    residualProgram217 m = (residualCodes217.map m.codeResidual).sum := by rfl

theorem residualProgram218_eq (m : MatchTable) :
    residualProgram218 m = (residualCodes218.map m.codeResidual).sum := by rfl

theorem residualProgram219_eq (m : MatchTable) :
    residualProgram219 m = (residualCodes219.map m.codeResidual).sum := by rfl

theorem residualProgram220_eq (m : MatchTable) :
    residualProgram220 m = (residualCodes220.map m.codeResidual).sum := by rfl

theorem residualProgram221_eq (m : MatchTable) :
    residualProgram221 m = (residualCodes221.map m.codeResidual).sum := by rfl

theorem residualProgram222_eq (m : MatchTable) :
    residualProgram222 m = (residualCodes222.map m.codeResidual).sum := by rfl

theorem residualProgram223_eq (m : MatchTable) :
    residualProgram223 m = (residualCodes223.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
