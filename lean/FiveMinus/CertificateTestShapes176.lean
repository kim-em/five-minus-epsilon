module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup176_check : validTestGroup flatCodes176 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes176 = true from rfl)

theorem validTestGroup177_check : validTestGroup flatCodes177 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes177 = true from rfl)

theorem validTestGroup178_check : validTestGroup flatCodes178 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes178 = true from rfl)

theorem validTestGroup179_check : validTestGroup flatCodes179 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes179 = true from rfl)

theorem validTestGroup180_check : validTestGroup flatCodes180 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes180 = true from rfl)

theorem validTestGroup181_check : validTestGroup flatCodes181 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes181 = true from rfl)

theorem validTestGroup182_check : validTestGroup flatCodes182 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes182 = true from rfl)

theorem validTestGroup183_check : validTestGroup flatCodes183 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes183 = true from rfl)

end FiveMinus.Certificate
