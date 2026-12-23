module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup10_eq (m : MatchTable) :
    compiledGroup10 m = (flatCodes10.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup10 m = (flatCodes10.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup11_eq (m : MatchTable) :
    compiledGroup11 m = (flatCodes11.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup11 m = (flatCodes11.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup12_eq (m : MatchTable) :
    compiledGroup12 m = (flatCodes12.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup12 m = (flatCodes12.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup13_eq (m : MatchTable) :
    compiledGroup13 m = (flatCodes13.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup13 m = (flatCodes13.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup14_eq (m : MatchTable) :
    compiledGroup14 m = (flatCodes14.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup14 m = (flatCodes14.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup15_eq (m : MatchTable) :
    compiledGroup15 m = (flatCodes15.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup15 m = (flatCodes15.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup16_eq (m : MatchTable) :
    compiledGroup16 m = (flatCodes16.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup16 m = (flatCodes16.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup17_eq (m : MatchTable) :
    compiledGroup17 m = (flatCodes17.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup17 m = (flatCodes17.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup18_eq (m : MatchTable) :
    compiledGroup18 m = (flatCodes18.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup18 m = (flatCodes18.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup19_eq (m : MatchTable) :
    compiledGroup19 m = (flatCodes19.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup19 m = (flatCodes19.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
