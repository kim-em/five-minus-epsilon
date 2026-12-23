module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup60_eq (m : MatchTable) :
    compiledGroup60 m = (flatCodes60.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup60 m = (flatCodes60.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup61_eq (m : MatchTable) :
    compiledGroup61 m = (flatCodes61.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup61 m = (flatCodes61.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup62_eq (m : MatchTable) :
    compiledGroup62 m = (flatCodes62.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup62 m = (flatCodes62.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup63_eq (m : MatchTable) :
    compiledGroup63 m = (flatCodes63.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup63 m = (flatCodes63.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup64_eq (m : MatchTable) :
    compiledGroup64 m = (flatCodes64.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup64 m = (flatCodes64.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup65_eq (m : MatchTable) :
    compiledGroup65 m = (flatCodes65.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup65 m = (flatCodes65.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup66_eq (m : MatchTable) :
    compiledGroup66 m = (flatCodes66.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup66 m = (flatCodes66.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup67_eq (m : MatchTable) :
    compiledGroup67 m = (flatCodes67.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup67 m = (flatCodes67.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup68_eq (m : MatchTable) :
    compiledGroup68 m = (flatCodes68.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup68 m = (flatCodes68.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup69_eq (m : MatchTable) :
    compiledGroup69 m = (flatCodes69.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup69 m = (flatCodes69.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
