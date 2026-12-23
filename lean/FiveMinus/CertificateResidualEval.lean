module

public import FiveMinus.CertificateRows
public import FiveMinus.CertificateMaskEval
public meta import Lean.Elab.Term
public meta import FiveMinus.CertificateData

@[expose] public section

/-! Refinement evaluation using the compact signed-residual records. -/

namespace FiveMinus.Certificate

theorem codeLabel_bit (code : ℕ) (i : Rim) (b : Fin 4) :
    (codeLabel code i).testBit b.val = codePattern code i b := by
  simp only [codeLabel, codePattern, show 16 = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, b.isLt,
    decide_true, Bool.true_and, Nat.testBit_shiftRight]

private theorem codeLabel_eq (code : ℕ) (i j : Rim) :
    codeLabel code i = codeLabel code j ↔ codePattern code i = codePattern code j := by
  constructor
  · intro h
    funext b
    rw [← codeLabel_bit, ← codeLabel_bit, h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 4
    · exact (codeLabel_bit code i ⟨k, hk⟩).trans ((congrFun h ⟨k, hk⟩).trans (codeLabel_bit code j ⟨k, hk⟩).symm)
    · have h₀ : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)
      unfold codeLabel
      rw [Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by decide)).trans_le h₀),
        Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by decide)).trans_le h₀)]

def codeRepresentative (code : ℕ) (i : Rim) : Rim :=
  ((List.finRange 14).find? (fun j => codeLabel code i == codeLabel code j)).getD i

theorem codeRepresentative_eq (code : ℕ) (i : Rim) :
    codeRepresentative code i = representative (codePattern code) i := by
  have h : (fun j => codeLabel code i == codeLabel code j) =
      (fun j => decide (codePattern code i = codePattern code j)) := by
    funext j
    rw [Bool.eq_iff_iff]
    simp [codeLabel_eq]
  rw [codeRepresentative, representative, h]

/-- The nontrivial comparisons between each position and its block representative. -/
def codeComparisons (code : ℕ) : List Chord :=
  (List.finRange 14).filterMap (fun i =>
    let j := codeRepresentative code i
    if i == j then none else some ⟨i, j, true⟩)

theorem codeComparisons_holds (code : ℕ) (p : Pattern) :
    (codeComparisons code).all (Chord.holds p) = true ↔
      ∀ i j, codePattern code i = codePattern code j → p i = p j := by
  rw [← partitionChords_holds]
  constructor
  · intro hc
    apply List.all_eq_true.mpr
    intro c hmem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    by_cases hi : i = codeRepresentative code i
    · simp only [Chord.holds, beq_true, decide_eq_true_eq, ← codeRepresentative_eq, ← hi]
    · have hmem' : (⟨i, representative (codePattern code) i, true⟩ : Chord) ∈ codeComparisons code := by
        apply List.mem_filterMap.mpr
        refine ⟨i, List.mem_finRange i, ?_⟩
        simp only [beq_iff_eq]
        rw [ite_eq_right hi, codeRepresentative_eq]
      exact List.all_eq_true.mp hc _ hmem'
  · intro hc
    apply List.all_eq_true.mpr
    intro c hmem
    obtain ⟨i, hi, heq⟩ := List.mem_filterMap.mp hmem
    simp only [beq_iff_eq] at heq
    by_cases h : i = codeRepresentative code i
    · rw [ite_eq_left h] at heq
      cases heq
    · have h' : (⟨i, representative (codePattern code) i, true⟩ : Chord) = c := by
        rw [ite_eq_right h, Option.some.injEq, codeRepresentative_eq] at heq
        exact heq
      subst c
      exact List.all_eq_true.mp hc _ (List.mem_map.mpr ⟨i, hi, rfl⟩)

/-- Arithmetic for a signed row, with the coefficient encoded after the rim labels. -/
def MatchTable.codeResidual (m : MatchTable) (code : ℕ) : ℤ :=
  let w := decodeSigned (code >>> 56)
  if w == 0 then 0 else w * m.maskValue (m.chordsMask (codeComparisons code))

theorem Batch.codeResidual_eq (b : Batch) (code : ℕ) {width : ℕ} (hw : 0 < width) :
    (b.matchTable width).codeResidual code = pack width b.length (fun i =>
      ResidualTerm.eval (b.pattern width i) ⟨codePattern code, decodeSigned (code >>> 56)⟩) := by
  by_cases hz : decodeSigned (code >>> 56) = 0
  · simp [MatchTable.codeResidual, hz, ResidualTerm.eval]
  · have h (a : ℕ) : (b.matchTable width).maskValue a = b.maskValue width a := rfl
    simp only [MatchTable.codeResidual, hz, beq_iff_eq, ite_false, h, b.table_chordsMask]
    rw [b.maskValue_eq _ hw, ← pack_mul]
    apply pack_congr
    intro i hi
    rw [b.chordsMask_testBit _ hw hi]
    simp only [ResidualTerm.eval, codeComparisons_holds, partitionChords_holds]
    split <;> simp

open Lean Elab Term in
private meta def emitResidual (m : Expr) (code : Nat) : Expr := Id.run do
  let coeff := decodeSigned (code >>> 56)
  if coeff == 0 then return mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0)
  let units := mkApp (mkConst ``MatchTable.units) m
  let land := mkApp2 (mkConst ``Nat.land)
  let mut seen : Array Nat := Array.replicate 16 14
  let mut masks : Array Expr := #[]
  for i in [:14] do
    let label := codeLabel code (Fin.ofNat 14 i)
    let rep := seen[label]!
    if rep == 14 then
      seen := seen.set! label i
    else
      masks := masks.push (mkApp (mkConst (``MatchTable ++ Name.mkSimple s!"eq{i}_{rep}")) m)
  let c := if coeff ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit coeff.toNat)
    else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (coeff.natAbs - 1))
  let mask := land (masks.foldr land units) units
  return mkApp2 (mkConst ``Int.mul) c (mkApp (mkConst ``Int.ofNat) mask)

open Lean Elab Term in
elab "certResidual%" m:ident s:str : term => do
  let m ← elabTerm m (some (mkConst ``MatchTable))
  let mut terms : Array Expr := #[]
  for literal in s.getString.splitOn "," do
    let some code := literal.toNat? | throwErrorAt s "expected decimal signed-residual records"
    terms := terms.push (emitResidual m code)
  return terms.foldr (mkApp2 (mkConst ``Int.add)) (mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0))

end FiveMinus.Certificate
