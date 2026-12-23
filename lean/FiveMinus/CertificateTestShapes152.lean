module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup152_check : validTestGroup flatCodes152 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes152 = true from rfl)

theorem validTestGroup153_check : validTestGroup flatCodes153 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes153 = true from rfl)

theorem validTestGroup154_check : validTestGroup flatCodes154 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes154 = true from rfl)

theorem validTestGroup155_check : validTestGroup flatCodes155 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes155 = true from rfl)

theorem validTestGroup156_check : validTestGroup flatCodes156 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes156 = true from rfl)

theorem validTestGroup157_check : validTestGroup flatCodes157 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes157 = true from rfl)

theorem validTestGroup158_check : validTestGroup flatCodes158 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes158 = true from rfl)

theorem validTestGroup159_check : validTestGroup flatCodes159 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes159 = true from rfl)

end FiveMinus.Certificate
