module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateResidualPrograms

@[expose] public section

/-! Correctness of a group of packed residual programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem residualProgram32_eq (m : MatchTable) :
    residualProgram32 m = (residualCodes32.map m.codeResidual).sum := by rfl

theorem residualProgram33_eq (m : MatchTable) :
    residualProgram33 m = (residualCodes33.map m.codeResidual).sum := by rfl

theorem residualProgram34_eq (m : MatchTable) :
    residualProgram34 m = (residualCodes34.map m.codeResidual).sum := by rfl

theorem residualProgram35_eq (m : MatchTable) :
    residualProgram35 m = (residualCodes35.map m.codeResidual).sum := by rfl

theorem residualProgram36_eq (m : MatchTable) :
    residualProgram36 m = (residualCodes36.map m.codeResidual).sum := by rfl

theorem residualProgram37_eq (m : MatchTable) :
    residualProgram37 m = (residualCodes37.map m.codeResidual).sum := by rfl

theorem residualProgram38_eq (m : MatchTable) :
    residualProgram38 m = (residualCodes38.map m.codeResidual).sum := by rfl

theorem residualProgram39_eq (m : MatchTable) :
    residualProgram39 m = (residualCodes39.map m.codeResidual).sum := by rfl

end FiveMinus.Certificate
