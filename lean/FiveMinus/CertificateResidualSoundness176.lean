module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram176_eq (m : MatchTable) :
    residualProgram176 m = (residualCodes176.map m.codeResidual).sum := by rfl

theorem residualProgram177_eq (m : MatchTable) :
    residualProgram177 m = (residualCodes177.map m.codeResidual).sum := by rfl

theorem residualProgram178_eq (m : MatchTable) :
    residualProgram178 m = (residualCodes178.map m.codeResidual).sum := by rfl

theorem residualProgram179_eq (m : MatchTable) :
    residualProgram179 m = (residualCodes179.map m.codeResidual).sum := by rfl

theorem residualProgram180_eq (m : MatchTable) :
    residualProgram180 m = (residualCodes180.map m.codeResidual).sum := by rfl

theorem residualProgram181_eq (m : MatchTable) :
    residualProgram181 m = (residualCodes181.map m.codeResidual).sum := by rfl

theorem residualProgram182_eq (m : MatchTable) :
    residualProgram182 m = (residualCodes182.map m.codeResidual).sum := by rfl

theorem residualProgram183_eq (m : MatchTable) :
    residualProgram183 m = (residualCodes183.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
