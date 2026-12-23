module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup70_eq (m : MatchTable) :
    compiledGroup70 m = (flatCodes70.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup70 m = (flatCodes70.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup71_eq (m : MatchTable) :
    compiledGroup71 m = (flatCodes71.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup71 m = (flatCodes71.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup72_eq (m : MatchTable) :
    compiledGroup72 m = (flatCodes72.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup72 m = (flatCodes72.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup73_eq (m : MatchTable) :
    compiledGroup73 m = (flatCodes73.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup73 m = (flatCodes73.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup74_eq (m : MatchTable) :
    compiledGroup74 m = (flatCodes74.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup74 m = (flatCodes74.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup75_eq (m : MatchTable) :
    compiledGroup75 m = (flatCodes75.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup75 m = (flatCodes75.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup76_eq (m : MatchTable) :
    compiledGroup76 m = (flatCodes76.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup76 m = (flatCodes76.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup77_eq (m : MatchTable) :
    compiledGroup77 m = (flatCodes77.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup77 m = (flatCodes77.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup78_eq (m : MatchTable) :
    compiledGroup78 m = (flatCodes78.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup78 m = (flatCodes78.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup79_eq (m : MatchTable) :
    compiledGroup79 m = (flatCodes79.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup79 m = (flatCodes79.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
