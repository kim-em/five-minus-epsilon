module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram96_eq (m : MatchTable) :
    residualProgram96 m = (residualCodes96.map m.codeResidual).sum := by rfl

theorem residualProgram97_eq (m : MatchTable) :
    residualProgram97 m = (residualCodes97.map m.codeResidual).sum := by rfl

theorem residualProgram98_eq (m : MatchTable) :
    residualProgram98 m = (residualCodes98.map m.codeResidual).sum := by rfl

theorem residualProgram99_eq (m : MatchTable) :
    residualProgram99 m = (residualCodes99.map m.codeResidual).sum := by rfl

theorem residualProgram100_eq (m : MatchTable) :
    residualProgram100 m = (residualCodes100.map m.codeResidual).sum := by rfl

theorem residualProgram101_eq (m : MatchTable) :
    residualProgram101 m = (residualCodes101.map m.codeResidual).sum := by rfl

theorem residualProgram102_eq (m : MatchTable) :
    residualProgram102 m = (residualCodes102.map m.codeResidual).sum := by rfl

theorem residualProgram103_eq (m : MatchTable) :
    residualProgram103 m = (residualCodes103.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
