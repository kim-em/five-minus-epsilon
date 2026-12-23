module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup30_eq (m : MatchTable) :
    compiledGroup30 m = (flatCodes30.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup30 m = (flatCodes30.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup31_eq (m : MatchTable) :
    compiledGroup31 m = (flatCodes31.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup31 m = (flatCodes31.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup32_eq (m : MatchTable) :
    compiledGroup32 m = (flatCodes32.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup32 m = (flatCodes32.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup33_eq (m : MatchTable) :
    compiledGroup33 m = (flatCodes33.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup33 m = (flatCodes33.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup34_eq (m : MatchTable) :
    compiledGroup34 m = (flatCodes34.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup34 m = (flatCodes34.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup35_eq (m : MatchTable) :
    compiledGroup35 m = (flatCodes35.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup35 m = (flatCodes35.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup36_eq (m : MatchTable) :
    compiledGroup36 m = (flatCodes36.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup36 m = (flatCodes36.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup37_eq (m : MatchTable) :
    compiledGroup37 m = (flatCodes37.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup37 m = (flatCodes37.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup38_eq (m : MatchTable) :
    compiledGroup38 m = (flatCodes38.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup38 m = (flatCodes38.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup39_eq (m : MatchTable) :
    compiledGroup39 m = (flatCodes39.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup39 m = (flatCodes39.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
