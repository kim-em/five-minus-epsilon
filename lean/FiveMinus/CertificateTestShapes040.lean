module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup40_check : validTestGroup flatCodes40 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes40 = true from rfl)

theorem validTestGroup41_check : validTestGroup flatCodes41 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes41 = true from rfl)

theorem validTestGroup42_check : validTestGroup flatCodes42 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes42 = true from rfl)

theorem validTestGroup43_check : validTestGroup flatCodes43 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes43 = true from rfl)

theorem validTestGroup44_check : validTestGroup flatCodes44 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes44 = true from rfl)

theorem validTestGroup45_check : validTestGroup flatCodes45 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes45 = true from rfl)

theorem validTestGroup46_check : validTestGroup flatCodes46 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes46 = true from rfl)

theorem validTestGroup47_check : validTestGroup flatCodes47 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes47 = true from rfl)

end FiveMinus.Certificate
