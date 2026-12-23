module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram128_eq (m : MatchTable) :
    residualProgram128 m = (residualCodes128.map m.codeResidual).sum := by rfl

theorem residualProgram129_eq (m : MatchTable) :
    residualProgram129 m = (residualCodes129.map m.codeResidual).sum := by rfl

theorem residualProgram130_eq (m : MatchTable) :
    residualProgram130 m = (residualCodes130.map m.codeResidual).sum := by rfl

theorem residualProgram131_eq (m : MatchTable) :
    residualProgram131 m = (residualCodes131.map m.codeResidual).sum := by rfl

theorem residualProgram132_eq (m : MatchTable) :
    residualProgram132 m = (residualCodes132.map m.codeResidual).sum := by rfl

theorem residualProgram133_eq (m : MatchTable) :
    residualProgram133 m = (residualCodes133.map m.codeResidual).sum := by rfl

theorem residualProgram134_eq (m : MatchTable) :
    residualProgram134 m = (residualCodes134.map m.codeResidual).sum := by rfl

theorem residualProgram135_eq (m : MatchTable) :
    residualProgram135 m = (residualCodes135.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
