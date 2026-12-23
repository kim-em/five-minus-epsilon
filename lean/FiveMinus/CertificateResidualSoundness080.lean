module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram80_eq (m : MatchTable) :
    residualProgram80 m = (residualCodes80.map m.codeResidual).sum := by rfl

theorem residualProgram81_eq (m : MatchTable) :
    residualProgram81 m = (residualCodes81.map m.codeResidual).sum := by rfl

theorem residualProgram82_eq (m : MatchTable) :
    residualProgram82 m = (residualCodes82.map m.codeResidual).sum := by rfl

theorem residualProgram83_eq (m : MatchTable) :
    residualProgram83 m = (residualCodes83.map m.codeResidual).sum := by rfl

theorem residualProgram84_eq (m : MatchTable) :
    residualProgram84 m = (residualCodes84.map m.codeResidual).sum := by rfl

theorem residualProgram85_eq (m : MatchTable) :
    residualProgram85 m = (residualCodes85.map m.codeResidual).sum := by rfl

theorem residualProgram86_eq (m : MatchTable) :
    residualProgram86 m = (residualCodes86.map m.codeResidual).sum := by rfl

theorem residualProgram87_eq (m : MatchTable) :
    residualProgram87 m = (residualCodes87.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
