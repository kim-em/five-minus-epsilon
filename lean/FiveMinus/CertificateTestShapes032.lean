module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup32_check : validTestGroup flatCodes32 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes32 = true from rfl)

theorem validTestGroup33_check : validTestGroup flatCodes33 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes33 = true from rfl)

theorem validTestGroup34_check : validTestGroup flatCodes34 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes34 = true from rfl)

theorem validTestGroup35_check : validTestGroup flatCodes35 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes35 = true from rfl)

theorem validTestGroup36_check : validTestGroup flatCodes36 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes36 = true from rfl)

theorem validTestGroup37_check : validTestGroup flatCodes37 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes37 = true from rfl)

theorem validTestGroup38_check : validTestGroup flatCodes38 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes38 = true from rfl)

theorem validTestGroup39_check : validTestGroup flatCodes39 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes39 = true from rfl)

end FiveMinus.Certificate
