module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram112_eq (m : MatchTable) :
    residualProgram112 m = (residualCodes112.map m.codeResidual).sum := by rfl

theorem residualProgram113_eq (m : MatchTable) :
    residualProgram113 m = (residualCodes113.map m.codeResidual).sum := by rfl

theorem residualProgram114_eq (m : MatchTable) :
    residualProgram114 m = (residualCodes114.map m.codeResidual).sum := by rfl

theorem residualProgram115_eq (m : MatchTable) :
    residualProgram115 m = (residualCodes115.map m.codeResidual).sum := by rfl

theorem residualProgram116_eq (m : MatchTable) :
    residualProgram116 m = (residualCodes116.map m.codeResidual).sum := by rfl

theorem residualProgram117_eq (m : MatchTable) :
    residualProgram117 m = (residualCodes117.map m.codeResidual).sum := by rfl

theorem residualProgram118_eq (m : MatchTable) :
    residualProgram118 m = (residualCodes118.map m.codeResidual).sum := by rfl

theorem residualProgram119_eq (m : MatchTable) :
    residualProgram119 m = (residualCodes119.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
