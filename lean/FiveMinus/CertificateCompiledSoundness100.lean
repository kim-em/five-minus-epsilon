module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup100_eq (m : MatchTable) :
    compiledGroup100 m = (flatCodes100.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup100 m = (flatCodes100.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup101_eq (m : MatchTable) :
    compiledGroup101 m = (flatCodes101.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup101 m = (flatCodes101.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup102_eq (m : MatchTable) :
    compiledGroup102 m = (flatCodes102.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup102 m = (flatCodes102.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup103_eq (m : MatchTable) :
    compiledGroup103 m = (flatCodes103.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup103 m = (flatCodes103.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup104_eq (m : MatchTable) :
    compiledGroup104 m = (flatCodes104.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup104 m = (flatCodes104.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup105_eq (m : MatchTable) :
    compiledGroup105 m = (flatCodes105.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup105 m = (flatCodes105.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup106_eq (m : MatchTable) :
    compiledGroup106 m = (flatCodes106.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup106 m = (flatCodes106.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup107_eq (m : MatchTable) :
    compiledGroup107 m = (flatCodes107.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup107 m = (flatCodes107.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup108_eq (m : MatchTable) :
    compiledGroup108 m = (flatCodes108.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup108 m = (flatCodes108.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup109_eq (m : MatchTable) :
    compiledGroup109 m = (flatCodes109.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup109 m = (flatCodes109.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
