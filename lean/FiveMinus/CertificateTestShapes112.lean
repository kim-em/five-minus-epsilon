module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup112_check : validTestGroup flatCodes112 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes112 = true from rfl)

theorem validTestGroup113_check : validTestGroup flatCodes113 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes113 = true from rfl)

theorem validTestGroup114_check : validTestGroup flatCodes114 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes114 = true from rfl)

theorem validTestGroup115_check : validTestGroup flatCodes115 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes115 = true from rfl)

theorem validTestGroup116_check : validTestGroup flatCodes116 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes116 = true from rfl)

theorem validTestGroup117_check : validTestGroup flatCodes117 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes117 = true from rfl)

theorem validTestGroup118_check : validTestGroup flatCodes118 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes118 = true from rfl)

theorem validTestGroup119_check : validTestGroup flatCodes119 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes119 = true from rfl)

end FiveMinus.Certificate
