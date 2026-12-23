module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup50_eq (m : MatchTable) :
    compiledGroup50 m = (flatCodes50.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup50 m = (flatCodes50.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup51_eq (m : MatchTable) :
    compiledGroup51 m = (flatCodes51.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup51 m = (flatCodes51.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup52_eq (m : MatchTable) :
    compiledGroup52 m = (flatCodes52.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup52 m = (flatCodes52.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup53_eq (m : MatchTable) :
    compiledGroup53 m = (flatCodes53.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup53 m = (flatCodes53.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup54_eq (m : MatchTable) :
    compiledGroup54 m = (flatCodes54.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup54 m = (flatCodes54.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup55_eq (m : MatchTable) :
    compiledGroup55 m = (flatCodes55.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup55 m = (flatCodes55.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup56_eq (m : MatchTable) :
    compiledGroup56 m = (flatCodes56.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup56 m = (flatCodes56.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup57_eq (m : MatchTable) :
    compiledGroup57 m = (flatCodes57.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup57 m = (flatCodes57.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup58_eq (m : MatchTable) :
    compiledGroup58 m = (flatCodes58.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup58 m = (flatCodes58.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup59_eq (m : MatchTable) :
    compiledGroup59 m = (flatCodes59.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup59 m = (flatCodes59.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
