module

public import FiveMinus.CertificateActualRows
public import FiveMinus.CertificatePatchPackedEval
public import FiveMinus.CertificateWeightedEval
public import FiveMinus.CertificateResidualPackedEval

@[expose] public section

/-! The double-wheel certificate identity on every listed rim pattern. -/

namespace FiveMinus.Certificate

theorem concrete_row_identity {i : ℕ} (hi : i < rimBatch.length) :
    400000000000 * evalRows (contactEval (rimBatch.pattern certificateWidth i)) patchRows =
      actualWeightedOrbit (rimBatch.pattern certificateWidth i) + residualAt (rimBatch.pattern certificateWidth i) :=
  actualRows_of_packed expectedPatch_verified expectedWeighted_verified expectedResidual_verified hi

end FiveMinus.Certificate
