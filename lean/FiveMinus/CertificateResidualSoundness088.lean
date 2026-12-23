module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram88_eq (m : MatchTable) :
    residualProgram88 m = (residualCodes88.map m.codeResidual).sum := by rfl

theorem residualProgram89_eq (m : MatchTable) :
    residualProgram89 m = (residualCodes89.map m.codeResidual).sum := by rfl

theorem residualProgram90_eq (m : MatchTable) :
    residualProgram90 m = (residualCodes90.map m.codeResidual).sum := by rfl

theorem residualProgram91_eq (m : MatchTable) :
    residualProgram91 m = (residualCodes91.map m.codeResidual).sum := by rfl

theorem residualProgram92_eq (m : MatchTable) :
    residualProgram92 m = (residualCodes92.map m.codeResidual).sum := by rfl

theorem residualProgram93_eq (m : MatchTable) :
    residualProgram93 m = (residualCodes93.map m.codeResidual).sum := by rfl

theorem residualProgram94_eq (m : MatchTable) :
    residualProgram94 m = (residualCodes94.map m.codeResidual).sum := by rfl

theorem residualProgram95_eq (m : MatchTable) :
    residualProgram95 m = (residualCodes95.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
