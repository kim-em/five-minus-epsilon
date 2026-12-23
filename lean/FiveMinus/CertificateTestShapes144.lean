module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup144_check : validTestGroup flatCodes144 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes144 = true from rfl)

theorem validTestGroup145_check : validTestGroup flatCodes145 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes145 = true from rfl)

theorem validTestGroup146_check : validTestGroup flatCodes146 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes146 = true from rfl)

theorem validTestGroup147_check : validTestGroup flatCodes147 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes147 = true from rfl)

theorem validTestGroup148_check : validTestGroup flatCodes148 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes148 = true from rfl)

theorem validTestGroup149_check : validTestGroup flatCodes149 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes149 = true from rfl)

theorem validTestGroup150_check : validTestGroup flatCodes150 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes150 = true from rfl)

theorem validTestGroup151_check : validTestGroup flatCodes151 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes151 = true from rfl)

end FiveMinus.Certificate
