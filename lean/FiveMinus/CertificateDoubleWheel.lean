module

public import FiveMinus.CertificatePartitionIdentity
public import FiveMinus.CertificatePatchChecked

@[expose] public section

/-! The exact double-wheel identity on every proper noncrossing rim partition. -/

namespace FiveMinus.Certificate

theorem concrete_partition_identity (p : NoncrossingPartition 14) (proper : ProperRim p) :
    400000000000 * evalRows (fun i => contactEval (densePattern p) (contactCode i)) patchExpansion =
      actualWeightedOrbit (densePattern p) + residualAt (densePattern p) := by
  rw [← patchRows_eval]
  exact concrete_partition_rows p proper

end FiveMinus.Certificate
