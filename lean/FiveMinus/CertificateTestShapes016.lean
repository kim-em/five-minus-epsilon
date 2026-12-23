module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup16_check : validTestGroup flatCodes16 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes16 = true from rfl)

theorem validTestGroup17_check : validTestGroup flatCodes17 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes17 = true from rfl)

theorem validTestGroup18_check : validTestGroup flatCodes18 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes18 = true from rfl)

theorem validTestGroup19_check : validTestGroup flatCodes19 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes19 = true from rfl)

theorem validTestGroup20_check : validTestGroup flatCodes20 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes20 = true from rfl)

theorem validTestGroup21_check : validTestGroup flatCodes21 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes21 = true from rfl)

theorem validTestGroup22_check : validTestGroup flatCodes22 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes22 = true from rfl)

theorem validTestGroup23_check : validTestGroup flatCodes23 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes23 = true from rfl)

end FiveMinus.Certificate
