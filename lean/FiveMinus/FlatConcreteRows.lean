module

public import FiveMinus.FlatConcreteExclusion
public import FiveMinus.CertificatePartitionIdentity

@[expose] public section

/-! Use the checked proper noncrossing rows in the geometric exclusion. -/

noncomputable section
namespace FiveMinus.Certificate

open SimpleGraph
open scoped Classical

private theorem rawFlatTests_eval (p : Pattern) :
    (rawFlatTests.map (fun t => t.eval p)).sum = weightedAt p := by
  unfold rawFlatTests weightedAt
  generalize flatCodeGroups = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, weightedGroupAt, ih]

theorem actualWeightedOrbit_eq (p : Pattern) : actualWeightedOrbit p = weightedOrbit p rawFlatTests := by
  unfold actualWeightedOrbit weightedOrbit rimSymmetries
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rawFlatTests_eval]
  change weightedAt p + weightedAt (p ∘ (· + 7)) + weightedAt (p ∘ (2 - ·)) +
    weightedAt (p ∘ (9 - ·)) = _
  ac_rfl

theorem concrete_decoded_row (p : Pattern) (hp : ∃ i : RimIndex (cycleGraph 14), Setoid.ker p = i.val.val) :
    400000000000 * evalRows (contactEval p) patchRows = weightedOrbit p rawFlatTests + residualAt p := by
  obtain ⟨i, hi⟩ := hp
  have proper : ProperRim i.val := by
    intro a
    apply i.property a (a + 1)
    apply cycleGraph_adj'.mpr
    right
    rw [add_comm a 1, add_sub_cancel_right]
    decide
  have same (a b : Rim) : p a = p b ↔ i.val.val.r a b := by
    rw [← hi]
    rfl
  rw [← actualWeightedOrbit_eq]
  exact concrete_pattern_identity p i.val proper same

end FiveMinus.Certificate

namespace FiveMinus.FlatHole

open Certificate SimpleGraph
open scoped Classical

universe u
variable {k l : ℕ} {H : SimpleGraph (Fin k)}
variable {V W : Type u} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {o : Outside H W} {d : Decomposition G o l}
variable {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {hs : d.original = ordinary s} {p : Piece s}

theorem excluded_of_validated_tests (F : FlatHole o p) (w : d.Witness s hs p)
    (closed : ContractionClosed.{u}) (size : Fintype.card W + p.order ≤ Fintype.card V)
    (P : PatchStageTrace)
    (hres : ∀ c ∈ residualGroups.flatten,
      ∃ i : RimIndex (cycleGraph 14), Setoid.ker (codePattern c) = i.val.val)
    (htests : ∀ t ∈ flatDrawnTests, t.valid = true) : False :=
  F.excluded_of_concrete_rows w closed size P hres htests concrete_decoded_row

end FiveMinus.FlatHole
