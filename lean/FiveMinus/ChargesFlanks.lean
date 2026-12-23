module

public import FiveMinus.ChargesShortCycles

@[expose] public section

/-! The separating-cycle restrictions on the two flanks of a split. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.FiveSpokes

open Finset
open scoped Classical

variable {D : Type*} {M : RotationSystem D} [Fintype D] (L : FiveSpokes M)

theorem flanks_nonadjacent (S : M.Sphere) (hEmpty : EmptySideThrough M S L.center) :
    ¬ M.underlyingGraph.Adj (L.neighbor 0) (L.neighbor 2) := by
  rintro ⟨_, d, htail, hhead⟩
  let forwards : Fin 3 → D := ![L.spoke 0, d, M.rev (L.spoke 2)]
  have tails : ∀ i, M.tail (forwards i) = (![L.center, L.neighbor 0, L.neighbor 2] : Fin 3 → _) i := by
    intro i
    fin_cases i
    · rfl
    · exact htail
    · rfl
  have injective : Function.Injective (M.tail ∘ forwards) := by
    have h₁ : L.center ≠ L.neighbor 0 := (L.noLoop 0).symm
    have h₂ : L.center ≠ L.neighbor 2 := (L.noLoop 2).symm
    have h₃ : L.neighbor 0 ≠ L.neighbor 2 := L.neighbor_ne (by decide)
    intro i j he
    change M.tail (forwards i) = M.tail (forwards j) at he
    rw [tails, tails] at he
    fin_cases i <;> fin_cases j <;> simp_all
  have chain (i : Fin 3) :
      M.head (forwards i) = M.tail (forwards (finRotate 3 i)) := by
    fin_cases i
    · exact htail.symm
    · exact hhead
    · change M.tail (M.rev (M.rev (L.spoke 2))) = M.tail (L.spoke 0)
      rw [M.rev_invol, L.central]
  let C := Cycle.ofShortDarts (M := M) (n := 3) (by decide) forwards injective chain
    (fun i => by fin_cases i <;> decide)
  have off {j : Fin 5} (hj₀ : j ≠ 0) (hj₂ : j ≠ 2) :
      L.neighbor j ∉ Set.range (M.tail ∘ C.forward) := by
    rintro ⟨i, hi⟩
    change M.tail (forwards i) = L.neighbor j at hi
    rw [tails] at hi
    fin_cases i
    · exact L.noLoop j hi.symm
    · exact L.neighbor_ne hj₀ hi.symm
    · exact L.neighbor_ne hj₂ hi.symm
  exact L.no_cut_between_flanks S C 0 (by decide) rfl
    (by change M.rev (M.rev (L.spoke 2)) = L.spoke 2; rw [M.rev_invol])
    (off (by decide) (by decide)) (Or.inl (off (by decide) (by decide))) hEmpty

/-- The flanks cannot have a common neighbour other than the centre and
the middle position, even when the short cycle would have a chord. -/
theorem flanks_common_neighbor (S : M.Sphere) (hEmpty : EmptySideThrough M S L.center)
    {x : M.Vertex} (h₀ : M.underlyingGraph.Adj (L.neighbor 0) x)
    (h₂ : M.underlyingGraph.Adj x (L.neighbor 2)) :
    x = L.center ∨ x = L.neighbor 1 := by
  by_contra! h
  obtain ⟨hx₀, d₀, ht₀, hh₀⟩ := h₀
  obtain ⟨hx₂, d₂, ht₂, hh₂⟩ := h₂
  let forwards : Fin 4 → D := ![L.spoke 0, d₀, d₂, M.rev (L.spoke 2)]
  have tails : ∀ i, M.tail (forwards i) =
      (![L.center, L.neighbor 0, x, L.neighbor 2] : Fin 4 → _) i := by
    intro i
    fin_cases i
    · rfl
    · exact ht₀
    · exact ht₂
    · rfl
  have injective : Function.Injective (M.tail ∘ forwards) := by
    have h₁ : L.center ≠ L.neighbor 0 := (L.noLoop 0).symm
    have h₂ : L.center ≠ L.neighbor 2 := (L.noLoop 2).symm
    have h₃ : L.neighbor 0 ≠ L.neighbor 2 := L.neighbor_ne (by decide)
    obtain ⟨hc, _⟩ := h
    intro i j he
    change M.tail (forwards i) = M.tail (forwards j) at he
    rw [tails, tails] at he
    fin_cases i <;> fin_cases j <;> simp_all
  have chain (i : Fin 4) :
      M.head (forwards i) = M.tail (forwards (finRotate 4 i)) := by
    fin_cases i
    · exact ht₀.symm
    · exact hh₀.trans ht₂.symm
    · exact hh₂
    · change M.tail (M.rev (M.rev (L.spoke 2))) = M.tail (L.spoke 0)
      rw [M.rev_invol, L.central]
  let C := Cycle.ofShortDarts (M := M) (n := 4) (by decide) forwards injective chain
    (fun i => by fin_cases i <;> decide)
  have off {j : Fin 5} (hj₀ : j ≠ 0) (hj₂ : j ≠ 2) (hjx : x ≠ L.neighbor j) :
      L.neighbor j ∉ Set.range (M.tail ∘ C.forward) := by
    rintro ⟨i, hi⟩
    change M.tail (forwards i) = L.neighbor j at hi
    rw [tails] at hi
    fin_cases i
    · exact L.noLoop j hi.symm
    · exact L.neighbor_ne hj₀ hi.symm
    · exact hjx hi
    · exact L.neighbor_ne hj₂ hi.symm
  have hright : L.neighbor 3 ∉ Set.range (M.tail ∘ C.forward) ∨
      L.neighbor 4 ∉ Set.range (M.tail ∘ C.forward) := by
    by_cases hx : x = L.neighbor 3
    · refine Or.inr (off (by decide) (by decide) ?_)
      exact hx ▸ L.neighbor_ne (by decide : (3 : Fin 5) ≠ 4)
    · exact Or.inl (off (by decide) (by decide) hx)
  exact L.no_cut_between_flanks S C 0 (by decide) rfl
    (by change M.rev (M.rev (L.spoke 2)) = L.spoke 2; rw [M.rev_invol])
    (off (by decide) (by decide) h.2) hright hEmpty

end FiveMinus.PlaneMap.RotationSystem.FiveSpokes
