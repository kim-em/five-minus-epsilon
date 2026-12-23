module

public import FiveMinus.CertificateChords

@[expose] public section

/-! Compact representations of the supplied tests and signed residual entries. -/

namespace FiveMinus.Certificate

def codeLabel (code : ℕ) (i : Rim) : ℕ := (code >>> (4 * i.val)) % 16

/-- The spoke list represented by its membership bits. -/
def decodeSpokes (word : ℕ) : List Rim := (List.finRange 14).filter (fun i => word.testBit i.val)

/-- Chord fields use four bits for each endpoint and one for the type of comparison. -/
def decodeChords : ℕ → ℕ → List Chord
  | 0, _ => []
  | fuel + 1, word =>
    if word == 0 then [] else
      let c : Chord := ⟨Fin.ofNat 14 (word % 16), Fin.ofNat 14 ((word >>> 4) % 16), word.testBit 8⟩
      c :: decodeChords fuel (word >>> 9)

/-- Store a numerator in 52 bits, then the spoke membership bits, then the chord fields. -/
def decodeTest (word : ℕ) : Test :=
  ⟨word % 2 ^ 52, decodeSpokes (word >>> 52), decodeChords 14 (word >>> 66)⟩

/-- A pair of chords with alternating endpoints cannot be drawn disjointly. -/
def Chord.crosses (a b : Chord) : Bool :=
  let i := min a.left a.right
  let j := max a.left a.right
  let u := min b.left b.right
  let v := max b.left b.right
  decide ((i < u ∧ u < j ∧ j < v) ∨ (u < i ∧ i < v ∧ v < j))

/-- The chord separates the two spoke endpoints into opposite open regions. -/
def Chord.separates (c : Chord) (u v : Rim) : Bool :=
  let i := min c.left c.right
  let j := max c.left c.right
  decide (i < u ∧ u < j ∧ (v < i ∨ j < v))

def Test.valid (t : Test) : Bool :=
  decide (t.spokes.length + t.chords.length ≤ 14) &&
    t.chords.all (fun c => c.left != c.right && t.chords.all (fun d => !(c.crosses d)) &&
      t.spokes.all (fun i => t.spokes.all (fun j => !(c.separates i j))))

/-- Signed integers with parity recording the sign. -/
def decodeSigned (word : ℕ) : ℤ :=
  if word % 2 = 0 then ((word / 2 : ℕ) : ℤ) else -((word / 2 : ℕ) : ℤ) - 1

end FiveMinus.Certificate
