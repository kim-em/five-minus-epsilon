module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram64_eq (m : MatchTable) :
    residualProgram64 m = (residualCodes64.map m.codeResidual).sum := by rfl

theorem residualProgram65_eq (m : MatchTable) :
    residualProgram65 m = (residualCodes65.map m.codeResidual).sum := by rfl

theorem residualProgram66_eq (m : MatchTable) :
    residualProgram66 m = (residualCodes66.map m.codeResidual).sum := by rfl

theorem residualProgram67_eq (m : MatchTable) :
    residualProgram67 m = (residualCodes67.map m.codeResidual).sum := by rfl

theorem residualProgram68_eq (m : MatchTable) :
    residualProgram68 m = (residualCodes68.map m.codeResidual).sum := by rfl

theorem residualProgram69_eq (m : MatchTable) :
    residualProgram69 m = (residualCodes69.map m.codeResidual).sum := by rfl

theorem residualProgram70_eq (m : MatchTable) :
    residualProgram70 m = (residualCodes70.map m.codeResidual).sum := by rfl

theorem residualProgram71_eq (m : MatchTable) :
    residualProgram71 m = (residualCodes71.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
