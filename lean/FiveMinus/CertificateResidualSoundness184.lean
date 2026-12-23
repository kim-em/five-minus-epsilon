module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram184_eq (m : MatchTable) :
    residualProgram184 m = (residualCodes184.map m.codeResidual).sum := by rfl

theorem residualProgram185_eq (m : MatchTable) :
    residualProgram185 m = (residualCodes185.map m.codeResidual).sum := by rfl

theorem residualProgram186_eq (m : MatchTable) :
    residualProgram186 m = (residualCodes186.map m.codeResidual).sum := by rfl

theorem residualProgram187_eq (m : MatchTable) :
    residualProgram187 m = (residualCodes187.map m.codeResidual).sum := by rfl

theorem residualProgram188_eq (m : MatchTable) :
    residualProgram188 m = (residualCodes188.map m.codeResidual).sum := by rfl

theorem residualProgram189_eq (m : MatchTable) :
    residualProgram189 m = (residualCodes189.map m.codeResidual).sum := by rfl

theorem residualProgram190_eq (m : MatchTable) :
    residualProgram190 m = (residualCodes190.map m.codeResidual).sum := by rfl

theorem residualProgram191_eq (m : MatchTable) :
    residualProgram191 m = (residualCodes191.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
