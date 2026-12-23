module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup140_eq (m : MatchTable) :
    compiledGroup140 m = (flatCodes140.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup140 m = (flatCodes140.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup141_eq (m : MatchTable) :
    compiledGroup141 m = (flatCodes141.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup141 m = (flatCodes141.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup142_eq (m : MatchTable) :
    compiledGroup142 m = (flatCodes142.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup142 m = (flatCodes142.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup143_eq (m : MatchTable) :
    compiledGroup143 m = (flatCodes143.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup143 m = (flatCodes143.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup144_eq (m : MatchTable) :
    compiledGroup144 m = (flatCodes144.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup144 m = (flatCodes144.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup145_eq (m : MatchTable) :
    compiledGroup145 m = (flatCodes145.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup145 m = (flatCodes145.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup146_eq (m : MatchTable) :
    compiledGroup146 m = (flatCodes146.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup146 m = (flatCodes146.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup147_eq (m : MatchTable) :
    compiledGroup147 m = (flatCodes147.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup147 m = (flatCodes147.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup148_eq (m : MatchTable) :
    compiledGroup148 m = (flatCodes148.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup148 m = (flatCodes148.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup149_eq (m : MatchTable) :
    compiledGroup149 m = (flatCodes149.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup149 m = (flatCodes149.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
