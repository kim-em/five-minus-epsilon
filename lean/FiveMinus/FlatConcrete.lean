module

public import FiveMinus.FlatWitness
public import FiveMinus.CertificateTests
public import FiveMinus.CertificatePatchTables
public import FiveMinus.CertificateResidualBounds

@[expose] public section

/-! Interpret the stored numerators and signed residual in the flat exclusion theorem. -/

noncomputable section
namespace FiveMinus.Certificate
open Finset SimpleGraph
open scoped Classical

set_option maxRecDepth 32768

def Test.relabel (t : Test) (f : Rim → Rim) : Test :=
  ⟨t.weight, t.spokes.map f, t.chords.map fun c => ⟨f c.left, f c.right, c.equal⟩⟩

private theorem distinctNames_map (p : Pattern) (f : Rim → Rim) (xs : List Rim) :
    distinctNames p (xs.map f) = distinctNames (p ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [distinctNames, List.all_map, Function.comp_def, ih]

theorem Test.relabel_eval (t : Test) (p : Pattern) (f : Rim → Rim) :
    (t.relabel f).eval p = t.eval (p ∘ f) := by
  simp only [Test.eval, Test.relabel, List.all_map, List.isEmpty_map, distinctNames_map]
  rfl

def rawFlatTests : List Test := flatCodeGroups.flatMap (List.map decodeTest)

def flatDrawnTests : List Test := rimSymmetries.flatMap (fun f => rawFlatTests.map (fun t => t.relabel f))

theorem flatDrawnTests_eval (p : Pattern) :
    (flatDrawnTests.map (fun t => t.eval p)).sum = weightedOrbit p rawFlatTests := by
  unfold flatDrawnTests weightedOrbit
  generalize rimSymmetries = fs
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [List.map_map, Function.comp_def, Test.relabel_eval, ih]

/-- Read one stored residual partition as a proper noncrossing rim index. -/
def residualIndex (h : ∀ c ∈ residualGroups.flatten,
    ∃ i : RimIndex (cycleGraph 14), Setoid.ker (codePattern c) = i.val.val)
    (c : {x // x ∈ residualGroups.flatten}) : RimIndex (cycleGraph 14) :=
  (h c.val c.property).choose

def flatSignedRows (h : ∀ c ∈ residualGroups.flatten,
    ∃ i : RimIndex (cycleGraph 14), Setoid.ker (codePattern c) = i.val.val) :
    List (RimIndex (cycleGraph 14) × ℤ) :=
  residualGroups.flatten.attach.map (fun c => (residualIndex h c, residualCoefficient c.val))

private theorem sum_map_flatten (f : ℕ → ℤ) (xs : List (List ℕ)) :
    (xs.flatten.map f).sum = (xs.map (fun ys => (ys.map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem flatSignedRows_balance (h) :
    residualEmpty - ((flatSignedRows h).map fun r => max 0 (-r.2)).sum = 3999961748 := by
  have hsum : ((flatSignedRows h).map fun r => max 0 (-r.2)).sum =
      (residualGroups.map negativeMass).sum := by
    unfold flatSignedRows
    rw [List.map_map]
    change _ = (residualGroups.map (fun ys => (ys.map (fun c => max 0 (-residualCoefficient c))).sum)).sum
    simpa only [Function.comp_def] using
      (congrArg List.sum (List.attach_map_val (l := residualGroups.flatten)
        (f := fun c => max 0 (-residualCoefficient c)))).trans (sum_map_flatten _ _)
  rw [hsum]
  exact residual_balance

theorem flatSignedRows_eval (h) (p : Pattern) :
    residualEmpty + ((flatSignedRows h).map (signedIndicator p)).sum = residualAt p := by
  have haux (c : {x // x ∈ residualGroups.flatten}) :
      signedIndicator p (residualIndex h c, residualCoefficient c.val) =
        ResidualTerm.eval p ⟨codePattern c.val, residualCoefficient c.val⟩ := by
    unfold signedIndicator ResidualTerm.eval
    have hce := (h c.val c.property).choose_spec
    have hprop : (residualIndex h c).agrees p ↔
        ((partitionChords (codePattern c.val)).all (Chord.holds p)) = true := by
      rw [partitionChords_holds]
      change (h c.val c.property).choose.val.val ≤ Setoid.ker p ↔
        Setoid.ker (codePattern c.val) ≤ Setoid.ker p
      exact Iff.of_eq (congrArg (fun q : Setoid Rim => q ≤ Setoid.ker p) hce.symm)
    simp only [hprop]
  unfold flatSignedRows
  rw [List.map_map]
  change residualEmpty + (residualGroups.flatten.attach.map
    (fun c => signedIndicator _ (residualIndex h c, residualCoefficient c.val))).sum = residualAt p
  simp_rw [haux]
  have hattach := congrArg List.sum (List.attach_map_val (l := residualGroups.flatten)
    (f := fun c => ResidualTerm.eval p ⟨codePattern c, residualCoefficient c⟩))
  rw [hattach, residualAt, add_comm]
  exact congrArg (· + residualEmpty) (sum_map_flatten _ _)

/-- The numerical identity on a proper noncrossing rim pattern, after decoding its actual
planar test insertions and the signed residual. -/
theorem flatDecodedRows {p : Pattern} (hres)
    (hpatch : readRim (cycleGraph 14) p (patchInsertion.fill.projectedVector (cycleGraph 14)) =
      (evalRows (contactEval p) patchRows : ℤ))
    (hrow : 400000000000 * evalRows (contactEval p) patchRows =
      weightedOrbit p rawFlatTests + residualAt p) :
    (400000000000 : ℝ) * readRim (cycleGraph 14) p
      (patchInsertion.fill.projectedVector (cycleGraph 14)) =
    (((flatDrawnTests.map fun t => t.eval p).sum + residualEmpty +
      ((flatSignedRows hres).map (signedIndicator p)).sum : ℤ) : ℝ) := by
  rw [hpatch, flatDrawnTests_eval, add_assoc, flatSignedRows_eval]
  exact_mod_cast hrow

end FiveMinus.Certificate
