module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup96_check : validTestGroup flatCodes96 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes96 = true from rfl)

theorem validTestGroup97_check : validTestGroup flatCodes97 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes97 = true from rfl)

theorem validTestGroup98_check : validTestGroup flatCodes98 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes98 = true from rfl)

theorem validTestGroup99_check : validTestGroup flatCodes99 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes99 = true from rfl)

theorem validTestGroup100_check : validTestGroup flatCodes100 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes100 = true from rfl)

theorem validTestGroup101_check : validTestGroup flatCodes101 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes101 = true from rfl)

theorem validTestGroup102_check : validTestGroup flatCodes102 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes102 = true from rfl)

theorem validTestGroup103_check : validTestGroup flatCodes103 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes103 = true from rfl)

end FiveMinus.Certificate
