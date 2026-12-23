module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup64_check : validTestGroup flatCodes64 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes64 = true from rfl)

theorem validTestGroup65_check : validTestGroup flatCodes65 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes65 = true from rfl)

theorem validTestGroup66_check : validTestGroup flatCodes66 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes66 = true from rfl)

theorem validTestGroup67_check : validTestGroup flatCodes67 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes67 = true from rfl)

theorem validTestGroup68_check : validTestGroup flatCodes68 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes68 = true from rfl)

theorem validTestGroup69_check : validTestGroup flatCodes69 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes69 = true from rfl)

theorem validTestGroup70_check : validTestGroup flatCodes70 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes70 = true from rfl)

theorem validTestGroup71_check : validTestGroup flatCodes71 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes71 = true from rfl)

end FiveMinus.Certificate
