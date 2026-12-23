module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup88_check : validTestGroup flatCodes88 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes88 = true from rfl)

theorem validTestGroup89_check : validTestGroup flatCodes89 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes89 = true from rfl)

theorem validTestGroup90_check : validTestGroup flatCodes90 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes90 = true from rfl)

theorem validTestGroup91_check : validTestGroup flatCodes91 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes91 = true from rfl)

theorem validTestGroup92_check : validTestGroup flatCodes92 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes92 = true from rfl)

theorem validTestGroup93_check : validTestGroup flatCodes93 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes93 = true from rfl)

theorem validTestGroup94_check : validTestGroup flatCodes94 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes94 = true from rfl)

theorem validTestGroup95_check : validTestGroup flatCodes95 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes95 = true from rfl)

end FiveMinus.Certificate
