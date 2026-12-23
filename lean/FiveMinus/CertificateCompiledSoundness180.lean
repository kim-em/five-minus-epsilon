module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup180_eq (m : MatchTable) :
    compiledGroup180 m = (flatCodes180.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup180 m = (flatCodes180.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup181_eq (m : MatchTable) :
    compiledGroup181 m = (flatCodes181.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup181 m = (flatCodes181.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup182_eq (m : MatchTable) :
    compiledGroup182 m = (flatCodes182.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup182 m = (flatCodes182.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup183_eq (m : MatchTable) :
    compiledGroup183 m = (flatCodes183.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup183 m = (flatCodes183.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup184_eq (m : MatchTable) :
    compiledGroup184 m = (flatCodes184.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup184 m = (flatCodes184.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup185_eq (m : MatchTable) :
    compiledGroup185 m = (flatCodes185.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup185 m = (flatCodes185.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup186_eq (m : MatchTable) :
    compiledGroup186 m = (flatCodes186.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup186 m = (flatCodes186.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup187_eq (m : MatchTable) :
    compiledGroup187 m = (flatCodes187.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup187 m = (flatCodes187.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup188_eq (m : MatchTable) :
    compiledGroup188 m = (flatCodes188.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup188 m = (flatCodes188.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup189_eq (m : MatchTable) :
    compiledGroup189 m = (flatCodes189.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup189 m = (flatCodes189.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
