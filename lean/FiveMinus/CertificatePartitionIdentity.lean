module

public import FiveMinus.CertificateConcrete
public import FiveMinus.CertificateRimCoverage

@[expose] public section

/-! The concrete identity, expressed on proper noncrossing rim partitions. -/

namespace FiveMinus.Certificate

private theorem samePattern_comp {p q : Pattern} (h : SamePattern p q) (f : Rim → Rim) :
    SamePattern (p ∘ f) (q ∘ f) := fun i j => h (f i) (f j)

private theorem samePattern_residualEval {p q : Pattern} (h : SamePattern p q) (t : ResidualTerm) :
    t.eval p = t.eval q := by
  simp only [ResidualTerm.eval, show Chord.holds p = Chord.holds q from funext h.chord_holds]

private theorem samePattern_residualAt {p q : Pattern} (h : SamePattern p q) :
    residualAt p = residualAt q := by
  have hgroup : residualGroupAt p = residualGroupAt q := by
    funext g
    unfold residualGroupAt
    apply congrArg List.sum
    exact List.map_congr_left (fun c _ => samePattern_residualEval h ⟨codePattern c, residualCoefficient c⟩)
  simp only [residualAt, hgroup]

private theorem samePattern_contactEval {p q : Pattern} (h : SamePattern p q) :
    contactEval p = contactEval q := by
  funext code
  have hf : componentFactor p = componentFactor q := by
    funext mask
    change 5 - (distinctNames p (decodeSpokes mask) : ℤ) = 5 - (distinctNames q (decodeSpokes mask) : ℤ)
    rw [h.distinctNames_eq]
  simp only [contactEval, hf]

private theorem samePattern_weightedAt {p q : Pattern} (h : SamePattern p q) :
    weightedAt p = weightedAt q := by
  have hgroup : weightedGroupAt p = weightedGroupAt q := by
    funext g
    unfold weightedGroupAt
    apply congrArg List.sum
    exact List.map_congr_left (fun c _ => h.test_eval (decodeTest c))
  simp only [weightedAt, hgroup]

private theorem samePattern_actualOrbit {p q : Pattern} (h : SamePattern p q) :
    actualWeightedOrbit p = actualWeightedOrbit q := by
  unfold actualWeightedOrbit
  rw [samePattern_weightedAt h, samePattern_weightedAt (samePattern_comp h (rimPermutation 1)),
    samePattern_weightedAt (samePattern_comp h (rimPermutation 2)),
    samePattern_weightedAt (samePattern_comp h (rimPermutation 3))]

/-- The patch coefficient table agrees with the four weighted images and the
signed refinement sum on every proper noncrossing equality pattern. -/
theorem concrete_pattern_identity (p : Pattern) (q : NoncrossingPartition 14)
    (proper : ProperRim q) (same : ∀ a b, p a = p b ↔ q.val.r a b) :
    400000000000 * evalRows (contactEval p) patchRows = actualWeightedOrbit p + residualAt p := by
  obtain ⟨i, hi, hp⟩ := rimBatch_covers q proper
  have hsame : SamePattern (rimBatch.pattern certificateWidth i) p := fun a b =>
    (hp a b).trans (same a b).symm
  have h := concrete_row_identity hi
  rw [samePattern_contactEval hsame, samePattern_actualOrbit hsame, samePattern_residualAt hsame] at h
  exact h

theorem concrete_partition_rows (p : NoncrossingPartition 14) (proper : ProperRim p) :
    400000000000 * evalRows (contactEval (densePattern p)) patchRows =
      actualWeightedOrbit (densePattern p) + residualAt (densePattern p) :=
  concrete_pattern_identity (densePattern p) p proper (densePattern_eq p)

end FiveMinus.Certificate
