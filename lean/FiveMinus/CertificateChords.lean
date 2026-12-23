module

public import FiveMinus.CertificatePacking
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Packed evaluation of the chord and star tests in the flat certificate. -/

namespace FiveMinus.Certificate

abbrev Rim := Fin 14
abbrev Pattern := Rim → Fin 4 → Bool

structure Chord where
  left : Rim
  right : Rim
  equal : Bool

structure Test where
  weight : ℕ
  spokes : List Rim
  chords : List Chord

/-- Whether the rim pattern satisfies the prescribed comparison. -/
def Chord.holds (p : Pattern) (c : Chord) : Bool :=
  (decide (p c.left = p c.right)) == c.equal

/-- Count names by recording only their last occurrence in the list. -/
def distinctNames (p : Pattern) : List Rim → ℕ
  | [] => 0
  | i :: is => (if is.all (fun j => !(decide (p i = p j))) then 1 else 0) + distinctNames p is

def Test.eval (p : Pattern) (t : Test) : ℤ :=
  if t.chords.all (Chord.holds p) then
    (t.weight : ℤ) * (if t.spokes.isEmpty then 1 else 5 - (distinctNames p t.spokes : ℤ))
  else 0

/-- Each plane records one of the four bits of the name at one rim position. -/
structure Batch where
  length : ℕ
  plane : Rim → Fin 4 → ℕ

variable {width : ℕ}

/-- Read a pattern from the data for a single lane. -/
def Batch.pattern (b : Batch) (width i : ℕ) : Pattern :=
  fun j bit => (b.plane j bit).testBit (width * i)

/-- A mask containing precisely the first bit of each lane. -/
def Batch.units (b : Batch) (width : ℕ) : ℕ := laneMaskFast width b.length

@[simp] theorem Batch.units_testBit (b : Batch) {i : ℕ} (hw : 0 < width) (hi : i < b.length) :
    (b.units width).testBit (width * i) = true := by
  unfold units
  rw [laneMaskFast_eq hw]
  unfold laneMask
  simpa [hi] using packNat_testBit (f := fun _ => 1)
    (fun _ (_ : _ < b.length) => Nat.one_lt_two_pow hw.ne') i 0 hw

/-- Equality masks use the four bit planes of each endpoint. -/
def Batch.equalMask (b : Batch) (width : ℕ) (u v : Rim) : ℕ :=
  let unit := b.units width
  let same (bit : Fin 4) := unit ^^^ (b.plane u bit ^^^ b.plane v bit)
  unit &&& same 0 &&& same 1 &&& same 2 &&& same 3

@[simp] theorem Batch.equalMask_testBit (b : Batch) (u v : Rim) {i : ℕ}
    (hw : 0 < width) (hi : i < b.length) :
    (b.equalMask width u v).testBit (width * i) = decide (b.pattern width i u = b.pattern width i v) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, funext_iff]
  have hxor (p q : Bool) : ((p ^^ q) = false) ↔ p = q := by cases p <;> cases q <;> simp
  simp only [equalMask, Nat.testBit_and, Nat.testBit_xor, b.units_testBit hw hi, pattern]
  simp only [Bool.and_eq_true, Bool.true_and, Bool.true_xor, Bool.not_eq_true', hxor]
  constructor
  · rintro ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

/-- Mask for the lanes satisfying a chord. -/
def Batch.chordMask (b : Batch) (width : ℕ) (c : Chord) : ℕ :=
  let eq := b.equalMask width c.left c.right
  if c.equal then eq else b.units width ^^^ eq

@[simp] theorem Batch.chordMask_testBit (b : Batch) (c : Chord) {i : ℕ}
    (hw : 0 < width) (hi : i < b.length) :
    (b.chordMask width c).testBit (width * i) = c.holds (b.pattern width i) := by
  unfold chordMask Chord.holds
  split <;> simp_all

/-- Intersect the masks for a list of chords. -/
def Batch.chordsMask (b : Batch) (width : ℕ) : List Chord → ℕ
  | [] => b.units width
  | c :: cs => b.chordMask width c &&& b.chordsMask width cs

@[simp] theorem Batch.chordsMask_testBit (b : Batch) (cs : List Chord) {i : ℕ}
    (hw : 0 < width) (hi : i < b.length) :
    (b.chordsMask width cs).testBit (width * i) = cs.all (Chord.holds (b.pattern width i)) := by
  induction cs with
  | nil => simp [chordsMask, b.units_testBit hw hi]
  | cons c cs ih => simp [chordsMask, b.chordMask_testBit c hw hi, ih]

/-- Signed integer representation of a mask, discarding bits outside the lanes. -/
def Batch.maskValue (b : Batch) (width m : ℕ) : ℤ := (m &&& b.units width : ℕ)

@[simp] theorem Batch.maskValue_eq (b : Batch) (m : ℕ) (hw : 0 < width) :
    b.maskValue width m = pack width b.length (fun i => if m.testBit (width * i) then 1 else 0) :=
  by simpa only [maskValue, units, laneMaskFast_eq hw] using mask_cast hw m

/-- Sum the masks selecting the last occurrence of a name, restricted to `active`. -/
def Batch.namesValue (b : Batch) (width active : ℕ) : List Rim → ℤ
  | [] => 0
  | v :: vs =>
    let unused := b.chordsMask width (vs.map (fun u => ⟨v, u, false⟩))
    b.maskValue width (active &&& unused) + b.namesValue width active vs

theorem Batch.namesValue_eq (b : Batch) (active : ℕ) (vs : List Rim) (hw : 0 < width) :
    b.namesValue width active vs =
      pack width b.length (fun i => if active.testBit (width * i) then
        (distinctNames (b.pattern width i) vs : ℤ) else 0) := by
  induction vs with
  | nil => simp [namesValue, distinctNames]
  | cons v vs ih =>
    simp only [namesValue, ih, b.maskValue_eq _ hw, ← pack_add]
    apply pack_congr
    intro i hi
    simp only [distinctNames, Nat.testBit_and, b.chordsMask_testBit _ hw hi, List.all_map]
    cases active.testBit (width * i) <;> simp [Chord.holds]

/-- Packed evaluation of one supplied test. -/
def Batch.testValue (b : Batch) (width : ℕ) (t : Test) : ℤ :=
  let active := b.chordsMask width t.chords
  let indicator := b.maskValue width active
  (t.weight : ℤ) * if t.spokes.isEmpty then indicator else
    5 * indicator - b.namesValue width active t.spokes

theorem Batch.testValue_eq (b : Batch) (t : Test) (hw : 0 < width) :
    b.testValue width t = pack width b.length (fun i => t.eval (b.pattern width i)) := by
  simp only [testValue, b.maskValue_eq _ hw]
  split
  · rw [← pack_mul]
    apply pack_congr
    intro i hi
    rw [b.chordsMask_testBit _ hw hi]
    simp [Test.eval, *]
  · rw [b.namesValue_eq _ _ hw, ← pack_mul, ← pack_sub, ← pack_mul]
    apply pack_congr
    intro i hi
    simp only [b.chordsMask_testBit _ hw hi, Test.eval]
    split <;> simp_all

/-- The total of a list of supplied weighted tests. -/
def Batch.testsValue (b : Batch) (width : ℕ) (ts : List Test) : ℤ :=
  (ts.map (b.testValue width)).sum

theorem Batch.testsValue_eq (b : Batch) (ts : List Test) (hw : 0 < width) :
    b.testsValue width ts = pack width b.length (fun i => (ts.map (fun t => t.eval (b.pattern width i))).sum) := by
  induction ts with
  | nil => simp [testsValue]
  | cons t ts ih =>
    simpa only [testsValue, List.map_cons, List.sum_cons, pack_add, b.testValue_eq t hw] using
      congrArg (fun s => b.testValue width t + s) ih

end FiveMinus.Certificate
