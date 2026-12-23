module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup110_eq (m : MatchTable) :
    compiledGroup110 m = (flatCodes110.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup110 m = (flatCodes110.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup111_eq (m : MatchTable) :
    compiledGroup111 m = (flatCodes111.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup111 m = (flatCodes111.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup112_eq (m : MatchTable) :
    compiledGroup112 m = (flatCodes112.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup112 m = (flatCodes112.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup113_eq (m : MatchTable) :
    compiledGroup113 m = (flatCodes113.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup113 m = (flatCodes113.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup114_eq (m : MatchTable) :
    compiledGroup114 m = (flatCodes114.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup114 m = (flatCodes114.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup115_eq (m : MatchTable) :
    compiledGroup115 m = (flatCodes115.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup115 m = (flatCodes115.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup116_eq (m : MatchTable) :
    compiledGroup116 m = (flatCodes116.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup116 m = (flatCodes116.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup117_eq (m : MatchTable) :
    compiledGroup117 m = (flatCodes117.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup117 m = (flatCodes117.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup118_eq (m : MatchTable) :
    compiledGroup118 m = (flatCodes118.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup118 m = (flatCodes118.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup119_eq (m : MatchTable) :
    compiledGroup119 m = (flatCodes119.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup119 m = (flatCodes119.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
