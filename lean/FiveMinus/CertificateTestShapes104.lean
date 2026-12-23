module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup104_check : validTestGroup flatCodes104 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes104 = true from rfl)

theorem validTestGroup105_check : validTestGroup flatCodes105 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes105 = true from rfl)

theorem validTestGroup106_check : validTestGroup flatCodes106 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes106 = true from rfl)

theorem validTestGroup107_check : validTestGroup flatCodes107 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes107 = true from rfl)

theorem validTestGroup108_check : validTestGroup flatCodes108 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes108 = true from rfl)

theorem validTestGroup109_check : validTestGroup flatCodes109 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes109 = true from rfl)

theorem validTestGroup110_check : validTestGroup flatCodes110 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes110 = true from rfl)

theorem validTestGroup111_check : validTestGroup flatCodes111 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes111 = true from rfl)

end FiveMinus.Certificate
