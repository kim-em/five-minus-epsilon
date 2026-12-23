module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup130_eq (m : MatchTable) :
    compiledGroup130 m = (flatCodes130.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup130 m = (flatCodes130.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup131_eq (m : MatchTable) :
    compiledGroup131 m = (flatCodes131.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup131 m = (flatCodes131.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup132_eq (m : MatchTable) :
    compiledGroup132 m = (flatCodes132.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup132 m = (flatCodes132.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup133_eq (m : MatchTable) :
    compiledGroup133 m = (flatCodes133.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup133 m = (flatCodes133.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup134_eq (m : MatchTable) :
    compiledGroup134 m = (flatCodes134.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup134 m = (flatCodes134.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup135_eq (m : MatchTable) :
    compiledGroup135 m = (flatCodes135.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup135 m = (flatCodes135.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup136_eq (m : MatchTable) :
    compiledGroup136 m = (flatCodes136.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup136 m = (flatCodes136.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup137_eq (m : MatchTable) :
    compiledGroup137 m = (flatCodes137.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup137 m = (flatCodes137.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup138_eq (m : MatchTable) :
    compiledGroup138 m = (flatCodes138.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup138 m = (flatCodes138.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup139_eq (m : MatchTable) :
    compiledGroup139 m = (flatCodes139.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup139 m = (flatCodes139.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
