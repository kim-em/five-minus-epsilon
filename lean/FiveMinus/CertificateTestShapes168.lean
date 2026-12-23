module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup168_check : validTestGroup flatCodes168 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes168 = true from rfl)

theorem validTestGroup169_check : validTestGroup flatCodes169 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes169 = true from rfl)

theorem validTestGroup170_check : validTestGroup flatCodes170 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes170 = true from rfl)

theorem validTestGroup171_check : validTestGroup flatCodes171 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes171 = true from rfl)

theorem validTestGroup172_check : validTestGroup flatCodes172 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes172 = true from rfl)

theorem validTestGroup173_check : validTestGroup flatCodes173 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes173 = true from rfl)

theorem validTestGroup174_check : validTestGroup flatCodes174 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes174 = true from rfl)

theorem validTestGroup175_check : validTestGroup flatCodes175 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes175 = true from rfl)

end FiveMinus.Certificate
