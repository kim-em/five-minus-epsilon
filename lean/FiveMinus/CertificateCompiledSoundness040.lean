module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup40_eq (m : MatchTable) :
    compiledGroup40 m = (flatCodes40.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup40 m = (flatCodes40.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup41_eq (m : MatchTable) :
    compiledGroup41 m = (flatCodes41.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup41 m = (flatCodes41.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup42_eq (m : MatchTable) :
    compiledGroup42 m = (flatCodes42.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup42 m = (flatCodes42.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup43_eq (m : MatchTable) :
    compiledGroup43 m = (flatCodes43.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup43 m = (flatCodes43.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup44_eq (m : MatchTable) :
    compiledGroup44 m = (flatCodes44.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup44 m = (flatCodes44.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup45_eq (m : MatchTable) :
    compiledGroup45 m = (flatCodes45.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup45 m = (flatCodes45.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup46_eq (m : MatchTable) :
    compiledGroup46 m = (flatCodes46.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup46 m = (flatCodes46.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup47_eq (m : MatchTable) :
    compiledGroup47 m = (flatCodes47.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup47 m = (flatCodes47.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup48_eq (m : MatchTable) :
    compiledGroup48 m = (flatCodes48.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup48 m = (flatCodes48.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup49_eq (m : MatchTable) :
    compiledGroup49 m = (flatCodes49.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup49 m = (flatCodes49.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
