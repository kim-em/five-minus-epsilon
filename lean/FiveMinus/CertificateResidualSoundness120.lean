module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram120_eq (m : MatchTable) :
    residualProgram120 m = (residualCodes120.map m.codeResidual).sum := by rfl

theorem residualProgram121_eq (m : MatchTable) :
    residualProgram121 m = (residualCodes121.map m.codeResidual).sum := by rfl

theorem residualProgram122_eq (m : MatchTable) :
    residualProgram122 m = (residualCodes122.map m.codeResidual).sum := by rfl

theorem residualProgram123_eq (m : MatchTable) :
    residualProgram123 m = (residualCodes123.map m.codeResidual).sum := by rfl

theorem residualProgram124_eq (m : MatchTable) :
    residualProgram124 m = (residualCodes124.map m.codeResidual).sum := by rfl

theorem residualProgram125_eq (m : MatchTable) :
    residualProgram125 m = (residualCodes125.map m.codeResidual).sum := by rfl

theorem residualProgram126_eq (m : MatchTable) :
    residualProgram126 m = (residualCodes126.map m.codeResidual).sum := by rfl

theorem residualProgram127_eq (m : MatchTable) :
    residualProgram127 m = (residualCodes127.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
