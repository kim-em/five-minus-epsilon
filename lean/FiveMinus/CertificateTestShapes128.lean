module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup128_check : validTestGroup flatCodes128 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes128 = true from rfl)

theorem validTestGroup129_check : validTestGroup flatCodes129 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes129 = true from rfl)

theorem validTestGroup130_check : validTestGroup flatCodes130 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes130 = true from rfl)

theorem validTestGroup131_check : validTestGroup flatCodes131 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes131 = true from rfl)

theorem validTestGroup132_check : validTestGroup flatCodes132 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes132 = true from rfl)

theorem validTestGroup133_check : validTestGroup flatCodes133 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes133 = true from rfl)

theorem validTestGroup134_check : validTestGroup flatCodes134 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes134 = true from rfl)

theorem validTestGroup135_check : validTestGroup flatCodes135 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes135 = true from rfl)

end FiveMinus.Certificate
