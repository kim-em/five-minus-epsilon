module

public import FiveMinus.PlaneMapSkeleton

@[expose] public section

/-! Retaining edges as transpositions while leaving discarded darts fixed. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Retained

open Equiv Equiv.Perm TauCeti
open scoped Classical

universe u

variable {D : Type u} {M : RotationSystem D} (S : M.Retained)

abbrev Discarded := {d : D // d ∉ S.darts}

def separate : S.Dart ⊕ S.Discarded ≃ D :=
  Equiv.sumCompl (· ∈ S.darts)

/-- Reverse retained darts and fix the discarded darts. -/
def partialRev : Perm D :=
  S.separate.permCongr ((M.rev.subtypePerm S.rev_mem).sumCongr 1)

theorem partialRev_apply (d : D) : S.partialRev d = if d ∈ S.darts then M.rev d else d := by
  by_cases h : d ∈ S.darts
  · let a : S.Dart := ⟨d,h⟩
    have e : S.separate (.inl a) = d := rfl
    rw [ite_eq_left h, ← e]
    simp only [partialRev, permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl]
    rfl
  · let a : S.Discarded := ⟨d,h⟩
    have e : S.separate (.inr a) = d := rfl
    rw [ite_eq_right h, ← e]
    simp only [partialRev, permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr,
      Perm.one_apply]

/-- An old vertex disappears from the retained map exactly when none of its darts is retained. -/
abbrev Isolated : Type u := {v : M.Vertex // ¬ ∃ d : S.Dart, M.tail d.val = v}

variable [Fintype D]

theorem orbitCount_partialRev_add_edgeCount :
    orbitCount S.partialRev + S.map.edgeCount = Nat.card D := by
  rw [partialRev, Equiv.orbitCount_permCongr, orbitCount_sumCongr, orbitCount_one]
  have card := Nat.card_congr S.separate
  rw [Nat.card_sum, (Nat.card_eq_fintype_card : Nat.card S.Dart = Fintype.card S.Dart),
    S.map.card_darts] at card
  change orbitCount S.map.rev + Nat.card S.Discarded + S.map.edgeCount = Nat.card D
  change S.map.edgeCount + Nat.card S.Discarded + S.map.edgeCount = Nat.card D
  omega

theorem vertexCount_add_isolated : S.map.vertexCount + Nat.card S.Isolated = M.vertexCount := by
  let e : S.map.Vertex ≃ Set.range S.vertexEmbedding :=
    Equiv.ofInjective _ S.vertexEmbedding.injective
  let i : ((Set.range S.vertexEmbedding)ᶜ : Set M.Vertex) ≃ S.Isolated :=
    Equiv.subtypeEquivRight fun v => by
      exact not_congr (S.vertexEmbedding_range v)
  let both : S.map.Vertex ⊕ S.Isolated ≃ M.Vertex :=
    (e.sumCongr i.symm).trans (Set.sumCompl (Set.range S.vertexEmbedding))
  have card := Nat.card_congr both
  rw [Nat.card_sum] at card
  simpa only [S.map.vertexCount_eq, M.vertexCount_eq, Nat.card_eq_fintype_card] using card

theorem vertexCount_add_of_isolated_equiv {k : ℕ} (e : Fin k ≃ S.Isolated) :
    S.map.vertexCount + k = M.vertexCount := by
  have card : Nat.card S.Isolated = k := (Nat.card_congr e.symm).trans (by simp)
  rw [← card]
  exact S.vertexCount_add_isolated

end FiveMinus.PlaneMap.RotationSystem.Retained
