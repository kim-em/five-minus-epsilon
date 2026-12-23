module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup160_check : validTestGroup flatCodes160 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes160 = true from rfl)

theorem validTestGroup161_check : validTestGroup flatCodes161 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes161 = true from rfl)

theorem validTestGroup162_check : validTestGroup flatCodes162 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes162 = true from rfl)

theorem validTestGroup163_check : validTestGroup flatCodes163 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes163 = true from rfl)

theorem validTestGroup164_check : validTestGroup flatCodes164 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes164 = true from rfl)

theorem validTestGroup165_check : validTestGroup flatCodes165 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes165 = true from rfl)

theorem validTestGroup166_check : validTestGroup flatCodes166 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes166 = true from rfl)

theorem validTestGroup167_check : validTestGroup flatCodes167 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes167 = true from rfl)

end FiveMinus.Certificate
