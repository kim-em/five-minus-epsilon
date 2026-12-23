module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup48_check : validTestGroup flatCodes48 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes48 = true from rfl)

theorem validTestGroup49_check : validTestGroup flatCodes49 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes49 = true from rfl)

theorem validTestGroup50_check : validTestGroup flatCodes50 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes50 = true from rfl)

theorem validTestGroup51_check : validTestGroup flatCodes51 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes51 = true from rfl)

theorem validTestGroup52_check : validTestGroup flatCodes52 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes52 = true from rfl)

theorem validTestGroup53_check : validTestGroup flatCodes53 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes53 = true from rfl)

theorem validTestGroup54_check : validTestGroup flatCodes54 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes54 = true from rfl)

theorem validTestGroup55_check : validTestGroup flatCodes55 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes55 = true from rfl)

end FiveMinus.Certificate
