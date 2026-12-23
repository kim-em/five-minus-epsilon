module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup90_eq (m : MatchTable) :
    compiledGroup90 m = (flatCodes90.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup90 m = (flatCodes90.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup91_eq (m : MatchTable) :
    compiledGroup91 m = (flatCodes91.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup91 m = (flatCodes91.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup92_eq (m : MatchTable) :
    compiledGroup92 m = (flatCodes92.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup92 m = (flatCodes92.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup93_eq (m : MatchTable) :
    compiledGroup93 m = (flatCodes93.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup93 m = (flatCodes93.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup94_eq (m : MatchTable) :
    compiledGroup94 m = (flatCodes94.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup94 m = (flatCodes94.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup95_eq (m : MatchTable) :
    compiledGroup95 m = (flatCodes95.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup95 m = (flatCodes95.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup96_eq (m : MatchTable) :
    compiledGroup96 m = (flatCodes96.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup96 m = (flatCodes96.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup97_eq (m : MatchTable) :
    compiledGroup97 m = (flatCodes97.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup97 m = (flatCodes97.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup98_eq (m : MatchTable) :
    compiledGroup98 m = (flatCodes98.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup98 m = (flatCodes98.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup99_eq (m : MatchTable) :
    compiledGroup99 m = (flatCodes99.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup99 m = (flatCodes99.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
