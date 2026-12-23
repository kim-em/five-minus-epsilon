module

public import FiveMinus.CertificateTests
public import FiveMinus.CertificateShapeMasks

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def validTestGroup (codes : List ℕ) : Bool := codes.all (fun code => (decodeTest code).valid)

noncomputable def validPackedGroup (codes : List ℕ) : Bool := codes.all (fun code => (decodeTest code).validPacked)

theorem validPackedGroup_eq (codes : List ℕ) : validPackedGroup codes = validTestGroup codes := by
  simp only [validTestGroup, validPackedGroup, Test.validPacked_eq]

theorem validTestGroup0_check : validTestGroup flatCodes0 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes0 = true from rfl)

theorem validTestGroup1_check : validTestGroup flatCodes1 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes1 = true from rfl)

theorem validTestGroup2_check : validTestGroup flatCodes2 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes2 = true from rfl)

theorem validTestGroup3_check : validTestGroup flatCodes3 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes3 = true from rfl)

theorem validTestGroup4_check : validTestGroup flatCodes4 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes4 = true from rfl)

theorem validTestGroup5_check : validTestGroup flatCodes5 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes5 = true from rfl)

theorem validTestGroup6_check : validTestGroup flatCodes6 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes6 = true from rfl)

theorem validTestGroup7_check : validTestGroup flatCodes7 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes7 = true from rfl)

end FiveMinus.Certificate
