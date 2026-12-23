module

public import FiveMinus.CertificateTestShapes000

@[expose] public section

/-! Exact shape checks for a group of supplied flat tests. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem validTestGroup184_check : validTestGroup flatCodes184 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes184 = true from rfl)

theorem validTestGroup185_check : validTestGroup flatCodes185 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes185 = true from rfl)

theorem validTestGroup186_check : validTestGroup flatCodes186 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes186 = true from rfl)

theorem validTestGroup187_check : validTestGroup flatCodes187 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes187 = true from rfl)

theorem validTestGroup188_check : validTestGroup flatCodes188 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes188 = true from rfl)

theorem validTestGroup189_check : validTestGroup flatCodes189 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes189 = true from rfl)

theorem validTestGroup190_check : validTestGroup flatCodes190 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes190 = true from rfl)

theorem validTestGroup191_check : validTestGroup flatCodes191 = true :=
  (validPackedGroup_eq _).symm.trans (show validPackedGroup flatCodes191 = true from rfl)

end FiveMinus.Certificate
