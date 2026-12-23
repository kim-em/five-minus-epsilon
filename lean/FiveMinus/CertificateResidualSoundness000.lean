module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram0_eq (m : MatchTable) :
    residualProgram0 m = (residualCodes0.map m.codeResidual).sum := by rfl

theorem residualProgram1_eq (m : MatchTable) :
    residualProgram1 m = (residualCodes1.map m.codeResidual).sum := by rfl

theorem residualProgram2_eq (m : MatchTable) :
    residualProgram2 m = (residualCodes2.map m.codeResidual).sum := by rfl

theorem residualProgram3_eq (m : MatchTable) :
    residualProgram3 m = (residualCodes3.map m.codeResidual).sum := by rfl

theorem residualProgram4_eq (m : MatchTable) :
    residualProgram4 m = (residualCodes4.map m.codeResidual).sum := by rfl

theorem residualProgram5_eq (m : MatchTable) :
    residualProgram5 m = (residualCodes5.map m.codeResidual).sum := by rfl

theorem residualProgram6_eq (m : MatchTable) :
    residualProgram6 m = (residualCodes6.map m.codeResidual).sum := by rfl

theorem residualProgram7_eq (m : MatchTable) :
    residualProgram7 m = (residualCodes7.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
