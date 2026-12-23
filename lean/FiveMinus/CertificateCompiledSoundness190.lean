module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup190_eq (m : MatchTable) :
    compiledGroup190 m = (flatCodes190.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup190 m = (flatCodes190.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup191_eq (m : MatchTable) :
    compiledGroup191 m = (flatCodes191.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup191 m = (flatCodes191.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup192_eq (m : MatchTable) :
    compiledGroup192 m = (flatCodes192.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup192 m = (flatCodes192.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup193_eq (m : MatchTable) :
    compiledGroup193 m = (flatCodes193.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup193 m = (flatCodes193.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup194_eq (m : MatchTable) :
    compiledGroup194 m = (flatCodes194.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup194 m = (flatCodes194.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup195_eq (m : MatchTable) :
    compiledGroup195 m = (flatCodes195.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup195 m = (flatCodes195.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup196_eq (m : MatchTable) :
    compiledGroup196 m = (flatCodes196.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup196 m = (flatCodes196.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup197_eq (m : MatchTable) :
    compiledGroup197 m = (flatCodes197.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup197 m = (flatCodes197.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup198_eq (m : MatchTable) :
    compiledGroup198 m = (flatCodes198.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup198 m = (flatCodes198.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
