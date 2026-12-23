module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram48_eq (m : MatchTable) :
    residualProgram48 m = (residualCodes48.map m.codeResidual).sum := by rfl

theorem residualProgram49_eq (m : MatchTable) :
    residualProgram49 m = (residualCodes49.map m.codeResidual).sum := by rfl

theorem residualProgram50_eq (m : MatchTable) :
    residualProgram50 m = (residualCodes50.map m.codeResidual).sum := by rfl

theorem residualProgram51_eq (m : MatchTable) :
    residualProgram51 m = (residualCodes51.map m.codeResidual).sum := by rfl

theorem residualProgram52_eq (m : MatchTable) :
    residualProgram52 m = (residualCodes52.map m.codeResidual).sum := by rfl

theorem residualProgram53_eq (m : MatchTable) :
    residualProgram53 m = (residualCodes53.map m.codeResidual).sum := by rfl

theorem residualProgram54_eq (m : MatchTable) :
    residualProgram54 m = (residualCodes54.map m.codeResidual).sum := by rfl

theorem residualProgram55_eq (m : MatchTable) :
    residualProgram55 m = (residualCodes55.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
