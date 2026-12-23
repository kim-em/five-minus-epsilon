module

public import FiveMinus.CertificateMatchTable
public import FiveMinus.CertificateData
public meta import Lean.Elab.Term

@[expose] public section

/-! Chord evaluation through named masks, with an elaborator for unrolled arithmetic. -/

namespace FiveMinus.Certificate

def MatchTable.chordMask (m : MatchTable) (c : Chord) : ℕ :=
  let eq := m.lookup c.left c.right
  if c.equal then eq else m.units ^^^ eq

def MatchTable.chordsMask (m : MatchTable) : List Chord → ℕ
  | [] => m.units
  | c :: cs => m.chordMask c &&& m.chordsMask cs

def MatchTable.maskValue (m : MatchTable) (a : ℕ) : ℤ := (a &&& m.units : ℕ)

def MatchTable.namesValue (m : MatchTable) (active : ℕ) : List Rim → ℤ
  | [] => 0
  | v :: vs =>
    let unused := m.chordsMask (vs.map (fun u => ⟨v, u, false⟩))
    m.maskValue (active &&& unused) + m.namesValue active vs

def MatchTable.testValue (m : MatchTable) (t : Test) : ℤ :=
  let active := m.chordsMask t.chords
  let indicator := m.maskValue active
  (t.weight : ℤ) * if t.spokes.isEmpty then indicator else
    5 * indicator - m.namesValue active t.spokes

theorem Batch.table_units (b : Batch) (width : ℕ) :
    (b.matchTable width).units = b.units width := rfl

theorem Batch.table_chordMask (b : Batch) (width : ℕ) (c : Chord) :
    (b.matchTable width).chordMask c = b.chordMask width c := by
  simp only [MatchTable.chordMask, chordMask, b.lookup_eq, b.table_units]

theorem Batch.table_chordsMask (b : Batch) (width : ℕ) (cs : List Chord) :
    (b.matchTable width).chordsMask cs = b.chordsMask width cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [MatchTable.chordsMask, chordsMask, b.table_chordMask, ih]

theorem Batch.table_namesValue (b : Batch) (width active : ℕ) (vs : List Rim) :
    (b.matchTable width).namesValue active vs = b.namesValue width active vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [MatchTable.namesValue, namesValue, b.table_chordsMask, ih, MatchTable.maskValue, maskValue,
      b.table_units]

theorem Batch.table_testValue (b : Batch) (width : ℕ) (t : Test) :
    (b.matchTable width).testValue t = b.testValue width t := by
  simp only [MatchTable.testValue, testValue, b.table_chordsMask, b.table_namesValue,
    MatchTable.maskValue, maskValue, b.table_units]

/-- Read and intersect consecutive chord fields. -/
def MatchTable.codeChordMask (m : MatchTable) : ℕ → ℕ → ℕ
  | 0, _ => m.units
  | fuel + 1, code =>
    if code == 0 then m.units else
      let c : Chord := ⟨Fin.ofNat 14 (code % 16), Fin.ofNat 14 ((code >>> 4) % 16), code.testBit 8⟩
      m.chordMask c &&& m.codeChordMask fuel (code >>> 9)

theorem MatchTable.codeChordMask_eq (m : MatchTable) (n code : ℕ) :
    m.codeChordMask n code = m.chordsMask (decodeChords n code) := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    simp only [codeChordMask, decodeChords]
    split <;> simp [chordsMask, ih]

/-- Common chord-only terms can use their raw fields directly. -/
def MatchTable.codeTest (m : MatchTable) (code : ℕ) : ℤ :=
  if (code >>> 52) % 2 ^ 14 == 0 then
    ((code % 2 ^ 52 : ℕ) : ℤ) * m.maskValue (m.codeChordMask 14 (code >>> 66))
  else m.testValue (decodeTest code)

theorem MatchTable.codeTest_eq (m : MatchTable) (code : ℕ) :
    m.codeTest code = m.testValue (decodeTest code) := by
  unfold codeTest
  split
  · rename_i h
    have hz : decodeSpokes (code >>> 52) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i _
      have hi : ((code >>> 52) % 2 ^ 14).testBit i.val = false := by simpa using congrArg (Nat.testBit · i.val) (beq_iff_eq.mp h)
      rw [Nat.testBit_mod_two_pow] at hi
      have hbit : (code >>> 52).testBit i.val = false := by
        simpa only [i.isLt, decide_true, Bool.true_and] using hi
      simp [hbit]
    simp [testValue, decodeTest, hz, m.codeChordMask_eq]
  · rfl

open Lean Elab Term in
private meta def emitTerm (m : Expr) (code : Nat) : Expr := Id.run do
  if (code >>> 52) % 2 ^ 14 != 0 then
    return mkApp2 (mkConst ``MatchTable.testValue) m (mkApp (mkConst ``decodeTest) (mkRawNatLit code))
  let units := mkApp (mkConst ``MatchTable.units) m
  let mut rest := code >>> 66
  let mut masks : Array Expr := #[]
  for _ in [:14] do
    if rest == 0 then break
    let u := (rest % 16) % 14
    let v := ((rest >>> 4) % 16) % 14
    let mask := mkApp (mkConst (``MatchTable ++ Name.mkSimple s!"eq{u}_{v}")) m
    masks := masks.push (if rest.testBit 8 then mask else mkApp2 (mkConst ``Nat.xor) units mask)
    rest := rest >>> 9
  let land := mkApp2 (mkConst ``Nat.land)
  let mask := land (masks.foldr land units) units
  let wt := mkRawNatLit (code % 2 ^ 52)
  return mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Nat.mul) wt mask)

open Lean Elab Term in
elab "certGroup%" m:ident s:str : term => do
  let m ← elabTerm m (some (mkConst ``MatchTable))
  let mut terms : Array Expr := #[]
  for literal in s.getString.splitOn "," do
    let some code := literal.toNat? | throwErrorAt s "expected decimal encoded tests"
    terms := terms.push (emitTerm m code)
  return terms.foldr (mkApp2 (mkConst ``Int.add)) (mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0))

end FiveMinus.Certificate
