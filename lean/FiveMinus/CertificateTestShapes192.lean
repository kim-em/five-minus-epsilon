module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup192_check : validTestGroup flatCodes192 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes192 = true from rfl)

theorem validTestGroup193_check : validTestGroup flatCodes193 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes193 = true from rfl)

theorem validTestGroup194_check : validTestGroup flatCodes194 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes194 = true from rfl)

theorem validTestGroup195_check : validTestGroup flatCodes195 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes195 = true from rfl)

theorem validTestGroup196_check : validTestGroup flatCodes196 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes196 = true from rfl)

theorem validTestGroup197_check : validTestGroup flatCodes197 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes197 = true from rfl)

theorem validTestGroup198_check : validTestGroup flatCodes198 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes198 = true from rfl)

end FiveMinus.Certificate
