module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram224_eq (m : MatchTable) :
    residualProgram224 m = (residualCodes224.map m.codeResidual).sum := by rfl

theorem residualProgram225_eq (m : MatchTable) :
    residualProgram225 m = (residualCodes225.map m.codeResidual).sum := by rfl

theorem residualProgram226_eq (m : MatchTable) :
    residualProgram226 m = (residualCodes226.map m.codeResidual).sum := by rfl

theorem residualProgram227_eq (m : MatchTable) :
    residualProgram227 m = (residualCodes227.map m.codeResidual).sum := by rfl

theorem residualProgram228_eq (m : MatchTable) :
    residualProgram228 m = (residualCodes228.map m.codeResidual).sum := by rfl

theorem residualProgram229_eq (m : MatchTable) :
    residualProgram229 m = (residualCodes229.map m.codeResidual).sum := by rfl

theorem residualProgram230_eq (m : MatchTable) :
    residualProgram230 m = (residualCodes230.map m.codeResidual).sum := by rfl

theorem residualProgram231_eq (m : MatchTable) :
    residualProgram231 m = (residualCodes231.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
