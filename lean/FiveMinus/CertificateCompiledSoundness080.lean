module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup80_eq (m : MatchTable) :
    compiledGroup80 m = (flatCodes80.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup80 m = (flatCodes80.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup81_eq (m : MatchTable) :
    compiledGroup81 m = (flatCodes81.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup81 m = (flatCodes81.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup82_eq (m : MatchTable) :
    compiledGroup82 m = (flatCodes82.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup82 m = (flatCodes82.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup83_eq (m : MatchTable) :
    compiledGroup83 m = (flatCodes83.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup83 m = (flatCodes83.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup84_eq (m : MatchTable) :
    compiledGroup84 m = (flatCodes84.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup84 m = (flatCodes84.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup85_eq (m : MatchTable) :
    compiledGroup85 m = (flatCodes85.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup85 m = (flatCodes85.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup86_eq (m : MatchTable) :
    compiledGroup86 m = (flatCodes86.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup86 m = (flatCodes86.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup87_eq (m : MatchTable) :
    compiledGroup87 m = (flatCodes87.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup87 m = (flatCodes87.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup88_eq (m : MatchTable) :
    compiledGroup88 m = (flatCodes88.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup88 m = (flatCodes88.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup89_eq (m : MatchTable) :
    compiledGroup89 m = (flatCodes89.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup89 m = (flatCodes89.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
