module

public import FiveMinus.StarGlueFirstFailure

@[expose] public section

/-! Subsets of the consecutive-member forest retain noncrossing equality components. -/

noncomputable section
namespace FiveMinus.RimIndex

open Finset SimpleGraph
open scoped Classical

variable {j : ℕ} {K : SimpleGraph (Fin j)} (i : RimIndex K)

private theorem walk_rel {J : SimpleGraph (Fin j)} (le : J ≤ i.forest) {a b : Fin j}
    (p : J.Walk a b) : i.val.val.r a b := by
  induction p with
  | nil => exact i.val.val.refl _
  | cons e p ih => exact i.val.val.trans (i.forest_rel (le e)) ih

private theorem walk_hits_between {J : SimpleGraph (Fin j)} (le : J ≤ i.forest)
    {a b c : Fin j} (p : J.Walk a c) (hab : a ≤ b) (hbc : b < c) (hr : i.val.val.r a b) :
    b ∈ p.support := by
  induction p with
  | nil => exact (not_lt_of_ge hab hbc).elim
  | @cons a u c e p ih =>
    have hae : i.forest.Adj a u := le e
    by_cases hub : u ≤ b
    · have hrel := i.val.val.trans (i.val.val.symm (i.forest_rel hae)) hr
      exact List.mem_cons_of_mem _ (ih hub hbc hrel)
    · have hbu : b < u := lt_of_not_ge hub
      have heq : a = b := by
        by_contra hne
        have hab' := lt_of_le_of_ne hab hne
        rcases hae with h | h
        · exact h.2.2 b hab' hbu hr
        · exact (hab'.trans hbu).not_gt h.1
      exact List.mem_cons.mpr (Or.inl heq.symm)

/-- If two pairs alternate on the rim, their connecting paths in a subgraph of the forest
meet in the same equality component. -/
theorem noncrossing_reachable {J : SimpleGraph (Fin j)} (le : J ≤ i.forest)
    {a b c d : Fin j} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : J.Reachable a c) (hbd : J.Reachable b d) : J.Reachable a b := by
  obtain ⟨p⟩ := hac
  obtain ⟨q⟩ := hbd
  have hr := i.val.property hab hbc hcd (i.walk_rel le p) (i.walk_rel le q)
  exact p.reachable_of_mem_support p.start_mem_support (i.walk_hits_between le p hab.le hbc hr)

/-- All equality and inequality subsets of a rim forest have noncrossing traces. -/
theorem noCrossing_of_forest (p : Insert j (Fin 0))
    (he : p.eqs ⊆ i.basisInsertion.eqs) (hn : p.neqs ⊆ i.basisInsertion.eqs) :
    p.fill.NoCrossing := by
  let _ : DecidableEq (Fin j ⊕ Fin 0) := fun a b => Classical.propDecidable (a = b)
  intro R hR a b c d hab hbc hcd h₁ h₂
  let S := p.eqs ∪ R
  let A := components S
  let J := A.comap (Sum.inl : Fin j → Fin j ⊕ Fin 0)
  have hs : S ⊆ i.basisInsertion.eqs := union_subset he ((mem_powerset.mp hR).trans hn)
  have hj : J ≤ i.forest := by
    intro x y h
    have hm : s(Sum.inl x, Sum.inl y) ∈ S := h.1
    obtain ⟨z, hz, hxy⟩ := (mem_pairs _ _ _).mp (hs hm)
    have hz' : z = s(x,y) := Sym2.map.injective Sum.inl_injective hxy
    exact mem_edgeFinset.mp (hz' ▸ hz)
  let up : J →g A := ⟨Sum.inl, fun {_ _} h => h⟩
  let down : A →g J := ⟨Sum.elim id Fin.elim0, by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact h
    · exact y.elim0
    · exact x.elim0
    · exact x.elim0⟩
  have h₁' : A.Reachable (.inl a) (.inl c) := ConnectedComponent.exact h₁
  have h₂' : A.Reachable (.inl b) (.inl d) := ConnectedComponent.exact h₂
  exact ConnectedComponent.sound ((i.noncrossing_reachable hj hab hbc hcd
    (h₁'.map down) (h₂'.map down)).map up)

/-- The indicator itself and its first-failure tests have noncrossing traces. -/
theorem basisInsertion_noCrossing : i.basisInsertion.fill.NoCrossing :=
  i.noCrossing_of_forest i.basisInsertion Subset.rfl (empty_subset _)

theorem complementTests_noCrossing {p : Insert j (Fin 0)} (hp : p ∈ i.complementTests) :
    p.fill.NoCrossing :=
  i.noCrossing_of_forest p (fun _ h => i.complementTests_edges hp (mem_union_left _ h))
    (fun _ h => i.complementTests_edges hp (mem_union_right _ h))

end FiveMinus.RimIndex
