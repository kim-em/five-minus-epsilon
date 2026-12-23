module

public import FiveMinus.FlatPatchMap
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! Reference six-dart rotations and the fourteen intervals between consecutive contacts. -/

namespace FiveMinus.Certificate.FlatPatchMap

def portHead : Fin 10 → Fin 6 → (Rim ⊕ Fin 10) :=
  ![![.inr 1, .inr 9, .inr 7, .inl 0, .inl 1, .inl 2],
    ![.inr 0, .inl 2, .inl 3, .inl 4, .inr 2, .inr 9],
    ![.inr 1, .inl 4, .inl 5, .inr 3, .inr 8, .inr 9],
    ![.inr 2, .inl 5, .inl 6, .inl 7, .inr 4, .inr 8],
    ![.inr 3, .inl 7, .inl 8, .inl 9, .inr 5, .inr 8],
    ![.inr 4, .inl 9, .inl 10, .inl 11, .inr 6, .inr 8],
    ![.inr 5, .inl 11, .inl 12, .inr 7, .inr 9, .inr 8],
    ![.inr 0, .inr 9, .inr 6, .inl 12, .inl 13, .inl 0],
    ![.inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 9],
    ![.inr 0, .inr 1, .inr 2, .inr 8, .inr 6, .inr 7]]

/-- The wheel vertex facing the rim edge from terminal `i` to terminal `i + 1`. -/
def arcCore : Rim → Fin 10 := ![0, 0, 1, 1, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7]

def arcStart : Rim → Fin 6 := ![3, 4, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1, 3, 4]

def arcEnd (i : Rim) : Fin 6 := arcStart i + 1

theorem arcPorts : ∀ i : Rim,
    portHead (arcCore i) (arcStart i) = .inl i ∧
    portHead (arcCore i) (arcEnd i) = .inl (i+1) := by
  decide +kernel

theorem arcStart_injective : ∀ i j : Rim,
    arcCore i = arcCore j → arcStart i = arcStart j → i = j := by
  decide +kernel

/-- At each terminal the two arc spokes coincide or bound a triangle with one core edge. -/
theorem sharedPorts : ∀ i : Rim,
    (arcCore (i-1) = arcCore i ∧ arcEnd (i-1) = arcStart i) ∨
    (portHead (arcCore (i-1)) (arcEnd (i-1)+1) = .inr (arcCore i) ∧
      portHead (arcCore i) (arcStart i-1) = .inr (arcCore (i-1))) := by
  decide +kernel

theorem port_terminal_cases : ∀ (i : Fin 10) (n : Fin 6) (j : Rim),
    portHead i n = .inl j →
    (i = arcCore j ∧ n = arcStart j) ∨ (i = arcCore (j-1) ∧ n = arcEnd (j-1)) := by
  decide +kernel

theorem contact_port : ∀ (i : Fin 10) (j : Rim), j ∈ decodeSpokes patchContacts[i.val]! ↔
    ∃ n : Fin 6, portHead i n = .inl j := by
  decide +kernel

theorem internal_port : ∀ i j : Fin 10, (i,j) ∈ patchEdges ∨ (j,i) ∈ patchEdges →
    ∃ n : Fin 6, portHead i n = .inr j := by
  decide +kernel

def retainedIndex (i : Rim) : Rim := i.rev - 1

theorem retainedIndex_next : ∀ i : Rim, retainedIndex (i+1) = retainedIndex i-1 := by
  decide +kernel

theorem retainedIndex_injective : ∀ i j : Rim, retainedIndex i = retainedIndex j → i = j := by
  decide +kernel

end FiveMinus.Certificate.FlatPatchMap
