module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram104_eq (m : MatchTable) :
    residualProgram104 m = (residualCodes104.map m.codeResidual).sum := by rfl

theorem residualProgram105_eq (m : MatchTable) :
    residualProgram105 m = (residualCodes105.map m.codeResidual).sum := by rfl

theorem residualProgram106_eq (m : MatchTable) :
    residualProgram106 m = (residualCodes106.map m.codeResidual).sum := by rfl

theorem residualProgram107_eq (m : MatchTable) :
    residualProgram107 m = (residualCodes107.map m.codeResidual).sum := by rfl

theorem residualProgram108_eq (m : MatchTable) :
    residualProgram108 m = (residualCodes108.map m.codeResidual).sum := by rfl

theorem residualProgram109_eq (m : MatchTable) :
    residualProgram109 m = (residualCodes109.map m.codeResidual).sum := by rfl

theorem residualProgram110_eq (m : MatchTable) :
    residualProgram110 m = (residualCodes110.map m.codeResidual).sum := by rfl

theorem residualProgram111_eq (m : MatchTable) :
    residualProgram111 m = (residualCodes111.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
