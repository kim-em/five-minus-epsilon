module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram144_eq (m : MatchTable) :
    residualProgram144 m = (residualCodes144.map m.codeResidual).sum := by rfl

theorem residualProgram145_eq (m : MatchTable) :
    residualProgram145 m = (residualCodes145.map m.codeResidual).sum := by rfl

theorem residualProgram146_eq (m : MatchTable) :
    residualProgram146 m = (residualCodes146.map m.codeResidual).sum := by rfl

theorem residualProgram147_eq (m : MatchTable) :
    residualProgram147 m = (residualCodes147.map m.codeResidual).sum := by rfl

theorem residualProgram148_eq (m : MatchTable) :
    residualProgram148 m = (residualCodes148.map m.codeResidual).sum := by rfl

theorem residualProgram149_eq (m : MatchTable) :
    residualProgram149 m = (residualCodes149.map m.codeResidual).sum := by rfl

theorem residualProgram150_eq (m : MatchTable) :
    residualProgram150 m = (residualCodes150.map m.codeResidual).sum := by rfl

theorem residualProgram151_eq (m : MatchTable) :
    residualProgram151 m = (residualCodes151.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
