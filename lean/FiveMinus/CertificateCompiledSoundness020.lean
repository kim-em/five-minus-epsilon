module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup20_eq (m : MatchTable) :
    compiledGroup20 m = (flatCodes20.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup20 m = (flatCodes20.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup21_eq (m : MatchTable) :
    compiledGroup21 m = (flatCodes21.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup21 m = (flatCodes21.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup22_eq (m : MatchTable) :
    compiledGroup22 m = (flatCodes22.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup22 m = (flatCodes22.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup23_eq (m : MatchTable) :
    compiledGroup23 m = (flatCodes23.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup23 m = (flatCodes23.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup24_eq (m : MatchTable) :
    compiledGroup24 m = (flatCodes24.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup24 m = (flatCodes24.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup25_eq (m : MatchTable) :
    compiledGroup25 m = (flatCodes25.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup25 m = (flatCodes25.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup26_eq (m : MatchTable) :
    compiledGroup26 m = (flatCodes26.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup26 m = (flatCodes26.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup27_eq (m : MatchTable) :
    compiledGroup27 m = (flatCodes27.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup27 m = (flatCodes27.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup28_eq (m : MatchTable) :
    compiledGroup28 m = (flatCodes28.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup28 m = (flatCodes28.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup29_eq (m : MatchTable) :
    compiledGroup29 m = (flatCodes29.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup29 m = (flatCodes29.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
