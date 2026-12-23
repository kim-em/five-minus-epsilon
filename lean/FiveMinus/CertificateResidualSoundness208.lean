module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram208_eq (m : MatchTable) :
    residualProgram208 m = (residualCodes208.map m.codeResidual).sum := by rfl

theorem residualProgram209_eq (m : MatchTable) :
    residualProgram209 m = (residualCodes209.map m.codeResidual).sum := by rfl

theorem residualProgram210_eq (m : MatchTable) :
    residualProgram210 m = (residualCodes210.map m.codeResidual).sum := by rfl

theorem residualProgram211_eq (m : MatchTable) :
    residualProgram211 m = (residualCodes211.map m.codeResidual).sum := by rfl

theorem residualProgram212_eq (m : MatchTable) :
    residualProgram212 m = (residualCodes212.map m.codeResidual).sum := by rfl

theorem residualProgram213_eq (m : MatchTable) :
    residualProgram213 m = (residualCodes213.map m.codeResidual).sum := by rfl

theorem residualProgram214_eq (m : MatchTable) :
    residualProgram214 m = (residualCodes214.map m.codeResidual).sum := by rfl

theorem residualProgram215_eq (m : MatchTable) :
    residualProgram215 m = (residualCodes215.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
