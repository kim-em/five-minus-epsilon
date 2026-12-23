module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup0_eq (m : MatchTable) :
    compiledGroup0 m = (flatCodes0.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup0 m = (flatCodes0.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup1_eq (m : MatchTable) :
    compiledGroup1 m = (flatCodes1.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup1 m = (flatCodes1.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup2_eq (m : MatchTable) :
    compiledGroup2 m = (flatCodes2.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup2 m = (flatCodes2.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup3_eq (m : MatchTable) :
    compiledGroup3 m = (flatCodes3.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup3 m = (flatCodes3.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup4_eq (m : MatchTable) :
    compiledGroup4 m = (flatCodes4.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup4 m = (flatCodes4.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup5_eq (m : MatchTable) :
    compiledGroup5 m = (flatCodes5.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup5 m = (flatCodes5.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup6_eq (m : MatchTable) :
    compiledGroup6 m = (flatCodes6.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup6 m = (flatCodes6.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup7_eq (m : MatchTable) :
    compiledGroup7 m = (flatCodes7.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup7 m = (flatCodes7.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup8_eq (m : MatchTable) :
    compiledGroup8 m = (flatCodes8.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup8 m = (flatCodes8.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup9_eq (m : MatchTable) :
    compiledGroup9 m = (flatCodes9.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup9 m = (flatCodes9.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
