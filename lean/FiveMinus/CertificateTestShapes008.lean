module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup8_check : validTestGroup flatCodes8 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes8 = true from rfl)

theorem validTestGroup9_check : validTestGroup flatCodes9 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes9 = true from rfl)

theorem validTestGroup10_check : validTestGroup flatCodes10 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes10 = true from rfl)

theorem validTestGroup11_check : validTestGroup flatCodes11 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes11 = true from rfl)

theorem validTestGroup12_check : validTestGroup flatCodes12 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes12 = true from rfl)

theorem validTestGroup13_check : validTestGroup flatCodes13 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes13 = true from rfl)

theorem validTestGroup14_check : validTestGroup flatCodes14 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes14 = true from rfl)

theorem validTestGroup15_check : validTestGroup flatCodes15 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes15 = true from rfl)

end FiveMinus.Certificate
