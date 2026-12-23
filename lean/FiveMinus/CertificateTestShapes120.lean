module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup120_check : validTestGroup flatCodes120 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes120 = true from rfl)

theorem validTestGroup121_check : validTestGroup flatCodes121 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes121 = true from rfl)

theorem validTestGroup122_check : validTestGroup flatCodes122 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes122 = true from rfl)

theorem validTestGroup123_check : validTestGroup flatCodes123 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes123 = true from rfl)

theorem validTestGroup124_check : validTestGroup flatCodes124 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes124 = true from rfl)

theorem validTestGroup125_check : validTestGroup flatCodes125 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes125 = true from rfl)

theorem validTestGroup126_check : validTestGroup flatCodes126 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes126 = true from rfl)

theorem validTestGroup127_check : validTestGroup flatCodes127 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes127 = true from rfl)

end FiveMinus.Certificate
