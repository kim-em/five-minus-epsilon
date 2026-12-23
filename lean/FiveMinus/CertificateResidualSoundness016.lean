module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram16_eq (m : MatchTable) :
    residualProgram16 m = (residualCodes16.map m.codeResidual).sum := by rfl

theorem residualProgram17_eq (m : MatchTable) :
    residualProgram17 m = (residualCodes17.map m.codeResidual).sum := by rfl

theorem residualProgram18_eq (m : MatchTable) :
    residualProgram18 m = (residualCodes18.map m.codeResidual).sum := by rfl

theorem residualProgram19_eq (m : MatchTable) :
    residualProgram19 m = (residualCodes19.map m.codeResidual).sum := by rfl

theorem residualProgram20_eq (m : MatchTable) :
    residualProgram20 m = (residualCodes20.map m.codeResidual).sum := by rfl

theorem residualProgram21_eq (m : MatchTable) :
    residualProgram21 m = (residualCodes21.map m.codeResidual).sum := by rfl

theorem residualProgram22_eq (m : MatchTable) :
    residualProgram22 m = (residualCodes22.map m.codeResidual).sum := by rfl

theorem residualProgram23_eq (m : MatchTable) :
    residualProgram23 m = (residualCodes23.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
