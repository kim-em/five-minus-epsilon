module

public import FiveMinus.StarWitness

@[expose] public section

/-! Colour symmetry factors out the part of a graph attached through at most one vertex. -/

noncomputable section
namespace FiveMinus

open Finset Polynomial SimpleGraph
open scoped Classical

variable {V Q : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The detached part includes its single attachment vertex, even if there are no edges from
that vertex to the detached vertices. -/
abbrev Detached (A : Finset V) (a : V) := {x : V // x ∉ A ∨ x = a}

def detachedGraph (G : SimpleGraph V) (A : Finset V) (a : V) : SimpleGraph (Detached A a) :=
  G.induce {x | x ∉ A ∨ x = a}

section Colours

variable [Inhabited Q] [DecidableEq Q]
variable {G : SimpleGraph V} {A : Finset V} {a : V} {b : Fin k → V} {c : Fin k → Q}

private abbrev Full := (NamedTest.ofGraph G univ).Solution b c
private abbrev Kept := (NamedTest.ofGraph G A).Solution b c
private abbrev anchor (A : Finset V) (a : V) : Detached A a := ⟨a, Or.inr rfl⟩

private def keepColour (hr : ∀ i, b i ∈ A) (f : Full (G := G) (b := b) (c := c)) :
    Kept (G := G) (A := A) (b := b) (c := c) := by
  let g : V → Q := fun x => if x ∈ A then f.val x else default
  refine ⟨g, ⟨?_, fun _ _ _ _ h => h.elim⟩, ?_, ?_⟩
  · intro x hx y hy h
    change x ∈ A at hx
    change y ∈ A at hy
    simpa [g, hx, hy] using f.property.1.1 x (mem_univ _) y (mem_univ _) h
  · intro i
    simpa [g, hr i] using f.property.2.1 i
  · intro x hx
    have hx' : x ∉ A := fun h => hx ((NamedTest.ofGraph G A).live_support b h)
    simp [g, hx']

private def detachColour (f : Full (G := G) (b := b) (c := c)) (q : Q) (A : Finset V) (a : V) :
    (detachedGraph G A a).Coloring Q :=
  Coloring.mk (fun x => Equiv.swap (f.val a) q (f.val x.val)) fun {x y} h =>
    (Equiv.swap (f.val a) q).injective.ne (f.property.1.1 x.val (mem_univ _) y.val (mem_univ _) h)

private def joinColour (hr : ∀ i, b i ∈ A) (hattach : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = a)
    (f : Kept (G := G) (A := A) (b := b) (c := c)) (g : (detachedGraph G A a).Coloring Q) :
    Full (G := G) (b := b) (c := c) := by
  let z := g (anchor A a)
  let g' := Equiv.swap z (f.val a)
  let joined : V → Q := fun x => if hx : x ∈ A then f.val x else g' (g ⟨x, Or.inl hx⟩)
  refine ⟨joined, ⟨?_, fun _ _ _ _ h => h.elim⟩, ?_, ?_⟩
  · intro x _ y _ h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa [joined, hx, hy] using f.property.1.1 x hx y hy h
    · have hxa := hattach x hx y hy h
      subst x
      have hg : g (anchor A a) ≠ g ⟨y, Or.inl hy⟩ := g.valid h
      have hh := g'.injective.ne hg
      simpa [joined, hx, hy, g', z, Equiv.swap_apply_left] using hh
    · have hya := hattach y hy x hx h.symm
      subst y
      have hg : g (anchor A a) ≠ g ⟨x, Or.inl hx⟩ := g.valid h.symm
      have hh := g'.injective.ne hg
      simpa [joined, hx, hy, g', z, Equiv.swap_apply_left] using hh.symm
    · have hg : g ⟨x, Or.inl hx⟩ ≠ g ⟨y, Or.inl hy⟩ := g.valid h
      simpa [joined, hx, hy] using g'.injective.ne hg
  · intro i
    simpa [joined, hr i] using f.property.2.1 i
  · intro x hx
    exact (hx ((NamedTest.ofGraph G univ).live_support b (mem_univ _))).elim

/-- Pair a whole-graph extension with an arbitrary colour. Restrict it to the retained part and
swap colours on the detached part so its attachment receives the arbitrary colour. -/
private noncomputable def solutionFactorEquiv (ha : a ∈ A) (hr : ∀ i, b i ∈ A)
    (hattach : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = a) :
    (Full (G := G) (b := b) (c := c) × Q) ≃
      (Kept (G := G) (A := A) (b := b) (c := c) × (detachedGraph G A a).Coloring Q) where
  toFun fg := (keepColour hr fg.1, detachColour fg.1 fg.2 A a)
  invFun fg := (joinColour hr hattach fg.1 fg.2, fg.2 (anchor A a))
  left_inv fg := by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases hx : x ∈ A
      · simp [joinColour, keepColour, hx]
      · have hs : (keepColour hr fg.1).val a = fg.1.val a := by simp [keepColour, ha]
        have hz : detachColour fg.1 fg.2 A a (anchor A a) = fg.2 := Equiv.swap_apply_left _ _
        change (if h : x ∈ A then (keepColour hr fg.1).val x else
          Equiv.swap (detachColour fg.1 fg.2 A a (anchor A a)) ((keepColour hr fg.1).val a)
            (detachColour fg.1 fg.2 A a ⟨x, Or.inl h⟩)) = fg.1.val x
        rw [dite_eq_right hx, hs, hz]
        change Equiv.swap fg.2 (fg.1.val a) (Equiv.swap (fg.1.val a) fg.2 (fg.1.val x)) = fg.1.val x
        rw [Equiv.swap_comm fg.2 (fg.1.val a), Equiv.swap_apply_self]

    · exact Equiv.swap_apply_left _ _
  right_inv fg := by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases hx : x ∈ A
      · simp [keepColour, joinColour, hx]
      · have hsupport : x ∉ (NamedTest.ofGraph G A).support b := by
          intro h
          rcases mem_union.mp h with h | h
          · exact hx h
          · obtain ⟨i, _, rfl⟩ := mem_image.mp h
            exact hx (hr i)
        simp [keepColour, hx, fg.1.property.2.2 x hsupport]
    · ext x
      change Equiv.swap ((joinColour hr hattach fg.1 fg.2).val a) (fg.2 (anchor A a))
        ((joinColour hr hattach fg.1 fg.2).val x.val) = fg.2 x
      have hanchor : (joinColour hr hattach fg.1 fg.2).val a = fg.1.val a := by
        simp [joinColour, ha]
      rw [hanchor]
      rcases x.property with hx | hx
      · have hh : (joinColour hr hattach fg.1 fg.2).val x.val =
            Equiv.swap (fg.2 (anchor A a)) (fg.1.val a) (fg.2 x) := by
          simp [joinColour, hx]
        rw [hh, Equiv.swap_comm (fg.1.val a) (fg.2 (anchor A a)), Equiv.swap_apply_self]
      · have hxa : x = anchor A a := Subtype.ext hx
        subst x
        rw [hanchor, Equiv.swap_apply_left]

/-- The unpinned colouring count of a detached part is the pinned count multiplied by the
palette size. This form avoids dividing by the palette size. -/
theorem named_solution_factor (ha : a ∈ A) (hr : ∀ i, b i ∈ A)
    (hattach : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = a) :
    Nat.card Q * Nat.card ((NamedTest.ofGraph G univ).Solution b c) =
      Nat.card ((detachedGraph G A a).Coloring Q) * Nat.card ((NamedTest.ofGraph G A).Solution b c) := by
  simpa only [Nat.card_prod, mul_comm] using Nat.card_congr (solutionFactorEquiv ha hr hattach)

end Colours
section Boundary

variable {H : SimpleGraph (Fin k)} (b : Fin k → V)
variable (L : StrongDual ℝ (RimIndex H → ℝ)) (admissible : NamedTest V → Prop)
variable (hL : ∀ {t}, admissible t → 0 ≤ L (t.boundaryVector b H))

/-- A five-colourable rooted critical graph has no proper set containing the rim whose only
possible edges to the omitted part go through a single vertex of the retained set. -/
theorem no_detached_part {G : SimpleGraph V} (hc : G.Colorable 5)
    (hcrit : (StarEvaluation.ofBoundary b H L admissible hL).RootedCritical G univ)
    {A : Finset V} {a : V} (hA : A ⊂ univ) (ha : a ∈ A) (hr : ∀ i, b i ∈ A)
    (hattach : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = a) : False := by
  let K := detachedGraph G A a
  let P := NamedTest.ofGraph G univ
  let R := NamedTest.ofGraph G A
  obtain ⟨j, hj⟩ := polynomial_chrom K
  have hfactor : (5 : ℝ) • P.boundaryVector b H = j.eval 5 • R.boundaryVector b H := by
    have he := Filling.projectedVector_scale_eq_of_counts (P.filling b) (R.filling b) H X j (by
      intro q hq c _
      let _ : NeZero q := ⟨hq.ne'⟩
      simp only [eval_X, hj, P.filling_count, R.filling_count, chrom_nat]
      exact_mod_cast (by simpa only [Nat.card_fin] using named_solution_factor (c := c) ha hr hattach))
    simpa only [eval_X] using he
  have hk : K.Colorable 5 := by
    obtain ⟨c⟩ := hc
    exact ⟨Coloring.mk (fun x => c x.val) fun h => c.valid h⟩
  have hjpos : 0 < j.eval 5 := lt_of_lt_of_le zero_lt_one ((hj 5).symm ▸ chrom_five K hk)
  have hrim : univ.image b ⊆ A := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hr i
  have hp := hcrit.deletion_pos hA hrim
  have hz := hcrit.zero
  change 0 < L (R.boundaryVector b H) at hp
  change L (P.boundaryVector b H) = 0 at hz
  have hv := congrArg L hfactor
  rw [map_smul, map_smul, hz, smul_zero, smul_eq_mul] at hv
  exact (mul_pos hjpos hp).ne' hv.symm

end Boundary

end FiveMinus
