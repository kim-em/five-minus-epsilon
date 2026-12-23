module

public import FiveMinus.Chords

@[expose] public section

/-! The graph of a chord system with an optional star at the boundary. -/

namespace FiveMinus
open SimpleGraph

/-- Add one new vertex, adjacent to the specified set of old vertices. -/
def withSpokes {W : Type*} (J : SimpleGraph W) (S : Set W) : SimpleGraph (Option W) where
  Adj
    | some a, some b => J.Adj a b
    | none, some b => b ∈ S
    | some a, none => a ∈ S
    | none, none => False
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm
  loopless := by
    constructor
    rintro (_ | a) h
    · exact h
    · exact h.ne rfl

/-- No chord separates two spokes strictly on opposite sides of that chord. -/
def StarCompatible {k : ℕ} (F : SimpleGraph (Fin k)) (S : Finset (Fin k)) : Prop :=
  ∀ ⦃i j a b⦄, F.Adj i j → a ∈ S → b ∈ S → i < a → a < j → (b < i ∨ j < b) → False

end FiveMinus
