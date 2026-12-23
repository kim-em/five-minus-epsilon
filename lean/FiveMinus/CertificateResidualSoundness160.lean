module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram160_eq (m : MatchTable) :
    residualProgram160 m = (residualCodes160.map m.codeResidual).sum := by rfl

theorem residualProgram161_eq (m : MatchTable) :
    residualProgram161 m = (residualCodes161.map m.codeResidual).sum := by rfl

theorem residualProgram162_eq (m : MatchTable) :
    residualProgram162 m = (residualCodes162.map m.codeResidual).sum := by rfl

theorem residualProgram163_eq (m : MatchTable) :
    residualProgram163 m = (residualCodes163.map m.codeResidual).sum := by rfl

theorem residualProgram164_eq (m : MatchTable) :
    residualProgram164 m = (residualCodes164.map m.codeResidual).sum := by rfl

theorem residualProgram165_eq (m : MatchTable) :
    residualProgram165 m = (residualCodes165.map m.codeResidual).sum := by rfl

theorem residualProgram166_eq (m : MatchTable) :
    residualProgram166 m = (residualCodes166.map m.codeResidual).sum := by rfl

theorem residualProgram167_eq (m : MatchTable) :
    residualProgram167 m = (residualCodes167.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
