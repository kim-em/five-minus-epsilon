module

public import FiveMinus.CertificateResidual
public import FiveMinus.CertificateRows

@[expose] public section

/-! Bounds for the signed refinement sums. -/

namespace FiveMinus.Certificate

def residualGroupAt (p : Pattern) (rs : List ℕ) : ℤ :=
  (rs.map (fun code => ResidualTerm.eval p ⟨codePattern code, residualCoefficient code⟩)).sum

def residualAt (p : Pattern) : ℤ := (residualGroups.map (residualGroupAt p)).sum + residualEmpty

theorem residualGroupAt_bound (p : Pattern) (rs : List ℕ) :
    (residualGroupAt p rs).natAbs ≤ absoluteMass rs := by
  apply sum_map_natAbs_le
  intro code _
  unfold ResidualTerm.eval
  split <;> simp

theorem residualAt_bound (p : Pattern) : (residualAt p).natAbs ≤ 4000075908 := by
  unfold residualAt
  apply (Int.natAbs_add_le _ _).trans
  rw [← residual_absMass]
  exact Nat.add_le_add_right (sum_map_natAbs_le _ _ _ (fun rs _ => residualGroupAt_bound p rs)) _

end FiveMinus.Certificate
