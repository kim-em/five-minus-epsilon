module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram56_eq (m : MatchTable) :
    residualProgram56 m = (residualCodes56.map m.codeResidual).sum := by rfl

theorem residualProgram57_eq (m : MatchTable) :
    residualProgram57 m = (residualCodes57.map m.codeResidual).sum := by rfl

theorem residualProgram58_eq (m : MatchTable) :
    residualProgram58 m = (residualCodes58.map m.codeResidual).sum := by rfl

theorem residualProgram59_eq (m : MatchTable) :
    residualProgram59 m = (residualCodes59.map m.codeResidual).sum := by rfl

theorem residualProgram60_eq (m : MatchTable) :
    residualProgram60 m = (residualCodes60.map m.codeResidual).sum := by rfl

theorem residualProgram61_eq (m : MatchTable) :
    residualProgram61 m = (residualCodes61.map m.codeResidual).sum := by rfl

theorem residualProgram62_eq (m : MatchTable) :
    residualProgram62 m = (residualCodes62.map m.codeResidual).sum := by rfl

theorem residualProgram63_eq (m : MatchTable) :
    residualProgram63 m = (residualCodes63.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
