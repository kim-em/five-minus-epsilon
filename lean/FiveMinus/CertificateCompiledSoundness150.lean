module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup150_eq (m : MatchTable) :
    compiledGroup150 m = (flatCodes150.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup150 m = (flatCodes150.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup151_eq (m : MatchTable) :
    compiledGroup151 m = (flatCodes151.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup151 m = (flatCodes151.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup152_eq (m : MatchTable) :
    compiledGroup152 m = (flatCodes152.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup152 m = (flatCodes152.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup153_eq (m : MatchTable) :
    compiledGroup153 m = (flatCodes153.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup153 m = (flatCodes153.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup154_eq (m : MatchTable) :
    compiledGroup154 m = (flatCodes154.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup154 m = (flatCodes154.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup155_eq (m : MatchTable) :
    compiledGroup155 m = (flatCodes155.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup155 m = (flatCodes155.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup156_eq (m : MatchTable) :
    compiledGroup156 m = (flatCodes156.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup156 m = (flatCodes156.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup157_eq (m : MatchTable) :
    compiledGroup157 m = (flatCodes157.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup157 m = (flatCodes157.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup158_eq (m : MatchTable) :
    compiledGroup158 m = (flatCodes158.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup158 m = (flatCodes158.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup159_eq (m : MatchTable) :
    compiledGroup159 m = (flatCodes159.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup159 m = (flatCodes159.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
