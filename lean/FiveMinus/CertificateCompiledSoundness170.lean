module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup170_eq (m : MatchTable) :
    compiledGroup170 m = (flatCodes170.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup170 m = (flatCodes170.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup171_eq (m : MatchTable) :
    compiledGroup171 m = (flatCodes171.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup171 m = (flatCodes171.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup172_eq (m : MatchTable) :
    compiledGroup172 m = (flatCodes172.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup172 m = (flatCodes172.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup173_eq (m : MatchTable) :
    compiledGroup173 m = (flatCodes173.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup173 m = (flatCodes173.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup174_eq (m : MatchTable) :
    compiledGroup174 m = (flatCodes174.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup174 m = (flatCodes174.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup175_eq (m : MatchTable) :
    compiledGroup175 m = (flatCodes175.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup175 m = (flatCodes175.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup176_eq (m : MatchTable) :
    compiledGroup176 m = (flatCodes176.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup176 m = (flatCodes176.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup177_eq (m : MatchTable) :
    compiledGroup177 m = (flatCodes177.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup177 m = (flatCodes177.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup178_eq (m : MatchTable) :
    compiledGroup178 m = (flatCodes178.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup178 m = (flatCodes178.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup179_eq (m : MatchTable) :
    compiledGroup179 m = (flatCodes179.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup179 m = (flatCodes179.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
