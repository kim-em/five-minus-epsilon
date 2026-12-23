module

public import FiveMinus.CertificateData
public import FiveMinus.CertificatePatchValues

@[expose] public section

/-! Exact row semantics for symmetrization and the signed residual. -/

namespace FiveMinus.Certificate

/-- The common signed offset used to read certified packed row values. -/
def rowOffset : ℕ := 2 ^ 62

/-- Decode the fourteen four-bit labels at the low end of a certificate code. -/
def codePattern (code : ℕ) : Pattern := fun i b => code.testBit (4 * i.val + b.val)

/-- The least rim position with the given name, using the position itself as a default. -/
def representative (p : Pattern) (i : Rim) : Rim :=
  ((List.finRange 14).find? (fun j => decide (p i = p j))).getD i

theorem representative_sound (p : Pattern) (i : Rim) : p i = p (representative p i) := by
  unfold representative
  cases h : (List.finRange 14).find? (fun j => decide (p i = p j)) with
  | none => rfl
  | some j =>
    exact of_decide_eq_true (show decide (p i = p j) = true from List.find?_some (p := fun j => decide (p i = p j)) h)

theorem representative_eq {p : Pattern} {i j : Rim} (h : p i = p j) :
    representative p i = representative p j := by
  unfold representative
  rw [h]
  cases hfind : (List.finRange 14).find? (fun k => decide (p j = p k)) with
  | some k => rfl
  | none =>
    have hnone := List.find?_eq_none.mp hfind
    exact False.elim (by simpa using hnone j (List.mem_finRange j))

/-- Two name assignments encode the same equality partition. -/
def SamePattern (p q : Pattern) : Prop := ∀ i j, p i = p j ↔ q i = q j

theorem samePattern_iff (p q : Pattern) :
    SamePattern p q ↔ (fun i => representative p i) = (fun i => representative q i) := by
  constructor
  · intro hp
    funext i
    have h : (fun j => decide (p i = p j)) = (fun j => decide (q i = q j)) :=
      funext (fun j => decide_eq_decide.mpr (hp i j))
    rw [representative, representative, h]
  · intro h i j
    have hi : representative p i = representative q i := congrFun h i
    have hj : representative p j = representative q j := congrFun h j
    constructor
    · intro hp
      exact (representative_sound q i).trans
        ((congrArg q (hi.symm.trans ((representative_eq hp).trans hj))).trans (representative_sound q j).symm)
    · intro hq
      exact (representative_sound p i).trans
        ((congrArg p (hi.trans ((representative_eq hq).trans hj.symm))).trans (representative_sound p j).symm)

theorem SamePattern.chord_holds {p q : Pattern} (h : SamePattern p q) (c : Chord) :
    c.holds p = c.holds q := by
  unfold Chord.holds
  rw [decide_eq_decide.mpr (h c.left c.right)]

theorem SamePattern.distinctNames_eq {p q : Pattern} (h : SamePattern p q) (vs : List Rim) :
    distinctNames p vs = distinctNames q vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hpred : (fun j => !(decide (p v = p j))) = (fun j => !(decide (q v = q j))) :=
      funext (fun j => congrArg Bool.not (decide_eq_decide.mpr (h v j)))
    rw [distinctNames, distinctNames, hpred, ih]

theorem SamePattern.test_eval {p q : Pattern} (h : SamePattern p q) (t : Test) :
    t.eval p = t.eval q := by
  simp only [Test.eval, show Chord.holds p = Chord.holds q from funext h.chord_holds, h.distinctNames_eq]

/-- A partition indicator imposes equality to a representative in every block. -/
def partitionChords (p : Pattern) : List Chord :=
  (List.finRange 14).map (fun i => ⟨i, representative p i, true⟩)

theorem partitionChords_holds (p q : Pattern) :
    (partitionChords p).all (Chord.holds q) = true ↔ ∀ i j, p i = p j → q i = q j := by
  simp only [partitionChords, List.all_map, List.all_eq_true, Function.comp_apply, List.mem_finRange,
    true_implies, Chord.holds, beq_true, decide_eq_true_eq]
  constructor
  · intro h i j hp
    exact (h i).trans ((congrArg q (representative_eq hp)).trans (h j).symm)
  · intro h i
    exact h _ _ (representative_sound p i)

/-- A weighted equality indicator in the signed residual. -/
structure ResidualTerm where
  pattern : Pattern
  coefficient : ℤ

/-- Signed coefficient on the closure condition for one partition. -/
def ResidualTerm.eval (p : Pattern) (t : ResidualTerm) : ℤ :=
  if (partitionChords t.pattern).all (Chord.holds p) then t.coefficient else 0

/-- Packed evaluation of a signed equality indicator. -/
def Batch.residualValue (b : Batch) (width : ℕ) (t : ResidualTerm) : ℤ :=
  t.coefficient * b.maskValue width (b.chordsMask width (partitionChords t.pattern))

theorem Batch.residualValue_eq (b : Batch) (t : ResidualTerm) {width : ℕ} (hw : 0 < width) :
    b.residualValue width t = pack width b.length (fun i => t.eval (b.pattern width i)) := by
  unfold residualValue
  rw [b.maskValue_eq _ hw, ← pack_mul]
  apply pack_congr
  intro i hi
  rw [b.chordsMask_testBit _ hw hi]
  unfold ResidualTerm.eval
  split <;> simp

/-- Relabel the rim positions of every pattern in the batch. -/
def Batch.relabel (b : Batch) (f : Rim → Rim) : Batch :=
  ⟨b.length, fun j bit => b.plane (f j) bit⟩

/-- The four symmetries in the supplied certificate. -/
def rimSymmetries : List (Rim → Rim) := [id, (· + 7), (2 - ·), (9 - ·)]

/-- The sum of the four images of the weighted tests on a rim pattern. -/
def weightedOrbit (p : Pattern) (ts : List Test) : ℤ :=
  (rimSymmetries.map (fun f => (ts.map (fun t => t.eval (p ∘ f))).sum)).sum

/-- The corresponding packed sum over all four images. -/
def Batch.weightedOrbit (b : Batch) (width : ℕ) (ts : List Test) : ℤ :=
  (rimSymmetries.map (fun f => (b.relabel f).testsValue width ts)).sum

theorem Batch.weightedOrbit_eq (b : Batch) (ts : List Test) {width : ℕ} (hw : 0 < width) :
    b.weightedOrbit width ts = pack width b.length (fun i => Certificate.weightedOrbit (b.pattern width i) ts) := by
  have h (fs : List (Rim → Rim)) :
      (fs.map (fun f => (b.relabel f).testsValue width ts)).sum =
        pack width b.length (fun i => (fs.map (fun f => (ts.map (fun t => t.eval (b.pattern width i ∘ f))).sum)).sum) := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [(b.relabel f).testsValue_eq ts hw, ih]
      exact (pack_add _ _).symm
  exact h rimSymmetries

/-- A packed identity gives a row-by-row identity in the exact signed arithmetic. -/
theorem Batch.exact_rows {b : Batch} {width : ℕ} {scale : ℤ}
    {patch weighted residue : ℕ → ℤ}
    (bound : ∀ i < b.length, (scale * patch i - (weighted i + residue i)).natAbs < 2 ^ width)
    (check : scale * pack width b.length patch =
      pack width b.length weighted + pack width b.length residue) :
    ∀ i < b.length, scale * patch i = weighted i + residue i := by
  rw [← pack_mul, ← pack_add] at check
  exact pack_eq bound check

end FiveMinus.Certificate
