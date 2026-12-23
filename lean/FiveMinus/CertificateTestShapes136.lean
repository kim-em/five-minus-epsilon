module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup136_check : validTestGroup flatCodes136 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes136 = true from rfl)

theorem validTestGroup137_check : validTestGroup flatCodes137 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes137 = true from rfl)

theorem validTestGroup138_check : validTestGroup flatCodes138 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes138 = true from rfl)

theorem validTestGroup139_check : validTestGroup flatCodes139 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes139 = true from rfl)

theorem validTestGroup140_check : validTestGroup flatCodes140 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes140 = true from rfl)

theorem validTestGroup141_check : validTestGroup flatCodes141 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes141 = true from rfl)

theorem validTestGroup142_check : validTestGroup flatCodes142 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes142 = true from rfl)

theorem validTestGroup143_check : validTestGroup flatCodes143 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes143 = true from rfl)

end FiveMinus.Certificate
