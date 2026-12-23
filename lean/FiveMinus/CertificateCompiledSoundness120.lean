module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup120_eq (m : MatchTable) :
    compiledGroup120 m = (flatCodes120.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup120 m = (flatCodes120.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup121_eq (m : MatchTable) :
    compiledGroup121 m = (flatCodes121.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup121 m = (flatCodes121.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup122_eq (m : MatchTable) :
    compiledGroup122 m = (flatCodes122.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup122 m = (flatCodes122.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup123_eq (m : MatchTable) :
    compiledGroup123 m = (flatCodes123.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup123 m = (flatCodes123.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup124_eq (m : MatchTable) :
    compiledGroup124 m = (flatCodes124.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup124 m = (flatCodes124.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup125_eq (m : MatchTable) :
    compiledGroup125 m = (flatCodes125.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup125 m = (flatCodes125.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup126_eq (m : MatchTable) :
    compiledGroup126 m = (flatCodes126.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup126 m = (flatCodes126.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup127_eq (m : MatchTable) :
    compiledGroup127 m = (flatCodes127.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup127 m = (flatCodes127.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup128_eq (m : MatchTable) :
    compiledGroup128 m = (flatCodes128.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup128 m = (flatCodes128.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup129_eq (m : MatchTable) :
    compiledGroup129 m = (flatCodes129.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup129 m = (flatCodes129.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
