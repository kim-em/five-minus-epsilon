module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup56_check : validTestGroup flatCodes56 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes56 = true from rfl)

theorem validTestGroup57_check : validTestGroup flatCodes57 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes57 = true from rfl)

theorem validTestGroup58_check : validTestGroup flatCodes58 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes58 = true from rfl)

theorem validTestGroup59_check : validTestGroup flatCodes59 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes59 = true from rfl)

theorem validTestGroup60_check : validTestGroup flatCodes60 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes60 = true from rfl)

theorem validTestGroup61_check : validTestGroup flatCodes61 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes61 = true from rfl)

theorem validTestGroup62_check : validTestGroup flatCodes62 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes62 = true from rfl)

theorem validTestGroup63_check : validTestGroup flatCodes63 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes63 = true from rfl)

end FiveMinus.Certificate
