module

public import FiveMinus.CertificateCompiledTests
public import FiveMinus.CertificateTests

@[expose] public section

/-! Correctness of a group of weighted arithmetic programs. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem compiledGroup160_eq (m : MatchTable) :
    compiledGroup160 m = (flatCodes160.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup160 m = (flatCodes160.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup161_eq (m : MatchTable) :
    compiledGroup161 m = (flatCodes161.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup161 m = (flatCodes161.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup162_eq (m : MatchTable) :
    compiledGroup162 m = (flatCodes162.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup162 m = (flatCodes162.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup163_eq (m : MatchTable) :
    compiledGroup163 m = (flatCodes163.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup163 m = (flatCodes163.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup164_eq (m : MatchTable) :
    compiledGroup164 m = (flatCodes164.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup164 m = (flatCodes164.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup165_eq (m : MatchTable) :
    compiledGroup165 m = (flatCodes165.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup165 m = (flatCodes165.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup166_eq (m : MatchTable) :
    compiledGroup166 m = (flatCodes166.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup166 m = (flatCodes166.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup167_eq (m : MatchTable) :
    compiledGroup167 m = (flatCodes167.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup167 m = (flatCodes167.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup168_eq (m : MatchTable) :
    compiledGroup168 m = (flatCodes168.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup168 m = (flatCodes168.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

theorem compiledGroup169_eq (m : MatchTable) :
    compiledGroup169 m = (flatCodes169.map (fun c => m.testValue (decodeTest c))).sum := by
  have h : compiledGroup169 m = (flatCodes169.map m.codeTest).sum := rfl
  rw [h]
  apply congrArg List.sum
  exact List.map_congr_left (fun c _ => m.codeTest_eq c)

end FiveMinus.Certificate
