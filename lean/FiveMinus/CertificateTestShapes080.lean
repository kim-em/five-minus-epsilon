module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup80_check : validTestGroup flatCodes80 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes80 = true from rfl)

theorem validTestGroup81_check : validTestGroup flatCodes81 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes81 = true from rfl)

theorem validTestGroup82_check : validTestGroup flatCodes82 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes82 = true from rfl)

theorem validTestGroup83_check : validTestGroup flatCodes83 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes83 = true from rfl)

theorem validTestGroup84_check : validTestGroup flatCodes84 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes84 = true from rfl)

theorem validTestGroup85_check : validTestGroup flatCodes85 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes85 = true from rfl)

theorem validTestGroup86_check : validTestGroup flatCodes86 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes86 = true from rfl)

theorem validTestGroup87_check : validTestGroup flatCodes87 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes87 = true from rfl)

end FiveMinus.Certificate
