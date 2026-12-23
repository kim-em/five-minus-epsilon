module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup72_check : validTestGroup flatCodes72 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes72 = true from rfl)

theorem validTestGroup73_check : validTestGroup flatCodes73 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes73 = true from rfl)

theorem validTestGroup74_check : validTestGroup flatCodes74 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes74 = true from rfl)

theorem validTestGroup75_check : validTestGroup flatCodes75 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes75 = true from rfl)

theorem validTestGroup76_check : validTestGroup flatCodes76 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes76 = true from rfl)

theorem validTestGroup77_check : validTestGroup flatCodes77 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes77 = true from rfl)

theorem validTestGroup78_check : validTestGroup flatCodes78 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes78 = true from rfl)

theorem validTestGroup79_check : validTestGroup flatCodes79 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes79 = true from rfl)

end FiveMinus.Certificate
