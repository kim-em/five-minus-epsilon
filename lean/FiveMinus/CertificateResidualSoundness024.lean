module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram24_eq (m : MatchTable) :
    residualProgram24 m = (residualCodes24.map m.codeResidual).sum := by rfl

theorem residualProgram25_eq (m : MatchTable) :
    residualProgram25 m = (residualCodes25.map m.codeResidual).sum := by rfl

theorem residualProgram26_eq (m : MatchTable) :
    residualProgram26 m = (residualCodes26.map m.codeResidual).sum := by rfl

theorem residualProgram27_eq (m : MatchTable) :
    residualProgram27 m = (residualCodes27.map m.codeResidual).sum := by rfl

theorem residualProgram28_eq (m : MatchTable) :
    residualProgram28 m = (residualCodes28.map m.codeResidual).sum := by rfl

theorem residualProgram29_eq (m : MatchTable) :
    residualProgram29 m = (residualCodes29.map m.codeResidual).sum := by rfl

theorem residualProgram30_eq (m : MatchTable) :
    residualProgram30 m = (residualCodes30.map m.codeResidual).sum := by rfl

theorem residualProgram31_eq (m : MatchTable) :
    residualProgram31 m = (residualCodes31.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
