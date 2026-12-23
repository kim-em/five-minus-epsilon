module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup24_check : validTestGroup flatCodes24 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes24 = true from rfl)

theorem validTestGroup25_check : validTestGroup flatCodes25 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes25 = true from rfl)

theorem validTestGroup26_check : validTestGroup flatCodes26 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes26 = true from rfl)

theorem validTestGroup27_check : validTestGroup flatCodes27 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes27 = true from rfl)

theorem validTestGroup28_check : validTestGroup flatCodes28 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes28 = true from rfl)

theorem validTestGroup29_check : validTestGroup flatCodes29 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes29 = true from rfl)

theorem validTestGroup30_check : validTestGroup flatCodes30 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes30 = true from rfl)

theorem validTestGroup31_check : validTestGroup flatCodes31 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes31 = true from rfl)

end FiveMinus.Certificate
