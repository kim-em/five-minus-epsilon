module

public import FiveMinus.StarRename

@[expose] public section

/-! Join an inner filling to a two-rim exterior and count its extensions with the outer rim
colours fixed. The inner names are allowed to repeat in the exterior. -/

noncomputable section
namespace FiveMinus

open Finset
open scoped Classical

/-- A filling with distinguished exterior names for the inner rim. The inner rim inequalities
are already present in the exterior. -/
structure RimExterior (k : ℕ) {j : ℕ} (K : SimpleGraph (Fin j)) (W : Type*) where
  outside : Filling (Fin k) W
  inner : Fin j → W
  innerEdges : ∀ ⦃a b⦄, K.Adj a b → s(inner a,inner b) ∈ outside.neqs

/-- Finite palette extensions, on any finite set of filling names. -/
noncomputable instance fillingExtensionsFintype {B W Q : Type*} [Finite W] [Finite Q]
    (t : Filling B W) (c : B → Q) : Fintype {f : W → Q // t.Allows c f} := Fintype.ofFinite _

namespace RimExterior

variable {k j : ℕ} {K : SimpleGraph (Fin j)} {W Q : Type*} {U : Type}
variable (E : RimExterior k K W) (p : Insert j U)

/-- Identify the inner rim of the insertion with its names in the exterior. -/
def joinMap : Fin j ⊕ U → W ⊕ U := Sum.map E.inner id

/-- The composed equality and inequality constraints with only the outer rim exposed. -/
def compose : Filling (Fin k) (W ⊕ U) where
  rim := Sum.inl ∘ E.outside.rim
  eqs := pairs Sum.inl E.outside.eqs ∪ pairs E.joinMap p.eqs
  neqs := pairs Sum.inl E.outside.neqs ∪ pairs E.joinMap p.neqs

private theorem matches_union {A : Type*} [DecidableEq (Sym2 A)] (S T : Finset (Sym2 A)) (f : A → Q) :
    Matches (S ∪ T) f ↔ Matches S f ∧ Matches T f := by
  simp only [Matches, mem_union]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun ⟨hS, hT⟩ e he => he.elim (hS e) (hT e)⟩

private theorem avoids_union {A : Type*} [DecidableEq (Sym2 A)] (S T : Finset (Sym2 A)) (f : A → Q) :
    Avoids (S ∪ T) f ↔ Avoids S f ∧ Avoids T f := by
  simp only [Avoids, mem_union]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun ⟨hS, hT⟩ e he => he.elim (hS e) (hT e)⟩

/-- Any assignment satisfying the exterior constraints is proper on the inner rim. -/
theorem respects_inner {c : Fin k → Q} {f : W → Q} (hf : E.outside.Allows c f) :
    Respects K (Setoid.ker (f ∘ E.inner)) := by
  intro a b hab
  simpa [Setoid.ker, Function.comp_apply] using hf.2 _ (E.innerEdges hab)

/-- A colouring of the joined test satisfies the exterior and the insertion separately. -/
theorem allows_compose (c : Fin k → Q) (f : W ⊕ U → Q) :
    (E.compose p).Allows c f ↔
      E.outside.Allows c (f ∘ Sum.inl) ∧ p.fill.Allows (f ∘ Sum.inl ∘ E.inner) (f ∘ E.joinMap) := by
  simp only [Filling.Allows, compose, matches_union, avoids_union, matches_pairs, avoids_pairs,
    Function.comp_apply, Insert.fill, joinMap, Sum.map_inl]
  have ht : ∀ _ : Fin j, True := fun _ => trivial
  tauto

/-- A joined extension is an exterior extension together with an extension of its induced
inner rim colours. -/
def composeEquiv (c : Fin k → Q) :
    {f : W ⊕ U → Q // (E.compose p).Allows c f} ≃
      Σ f : {f : W → Q // E.outside.Allows c f}, {g : Fin j ⊕ U → Q // p.fill.Allows (f.val ∘ E.inner) g} where
  toFun f :=
    let h := (E.allows_compose p c f.val).mp f.property
    ⟨⟨f.val ∘ Sum.inl, h.1⟩, ⟨f.val ∘ E.joinMap, h.2⟩⟩
  invFun fg := by
    let f := Sum.elim fg.1.val (fg.2.val ∘ Sum.inr)
    have he : f ∘ E.joinMap = fg.2.val := by
      funext x
      cases x with
      | inl i => exact (fg.2.property.1.1 i).symm
      | inr i => rfl
    exact ⟨f, (E.allows_compose p c f).mpr ⟨fg.1.property, he.symm ▸ fg.2.property⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    cases x <;> rfl
  right_inv fg := by
    refine Sigma.ext (Subtype.ext rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    funext x
    cases x with
    | inl i => exact (fg.2.property.1.1 i).symm
    | inr i => rfl

/-- Composition counts the insertion extensions separately for each exterior extension. -/
theorem count_compose [Finite W] [Finite U] [Finite Q] (c : Fin k → Q) :
    (E.compose p).count c = ∑ f : {f : W → Q // E.outside.Allows c f}, p.fill.count (f.val ∘ E.inner) := by
  exact (Nat.card_congr (E.composeEquiv p c)).trans Nat.card_sigma

/-- The empty inner insertion, using no names besides the inner rim. -/
def emptyInsertion (j : ℕ) : Insert j (Fin 0) := ⟨∅, ∅⟩

/-- Gluing the empty filling leaves the exterior count unchanged. -/
theorem count_compose_empty [Finite W] [Finite Q] (c : Fin k → Q) :
    (E.compose (emptyInsertion j)).count c = E.outside.count c := by
  rw [E.count_compose]
  have hcount (d : Fin j → Q) : (emptyInsertion j).fill.count d = 1 := by
    let g : Fin j ⊕ Fin 0 → Q := Sum.elim d Fin.elim0
    let _ : Unique {f : Fin j ⊕ Fin 0 → Q // (emptyInsertion j).fill.Allows d f} :=
      ⟨⟨g, by simp [g, emptyInsertion, Insert.fill, Filling.Allows, Matches, Avoids]⟩,
        fun f => by
          apply Subtype.ext
          funext x
          cases x with
          | inl i => exact f.property.1.1 i
          | inr i => exact i.elim0⟩
    exact Nat.card_unique
  simp_rw [hcount, sum_const, nsmul_eq_mul, mul_one, card_univ]
  rw [Filling.count, Nat.card_eq_fintype_card]
  rfl

end RimExterior
end FiveMinus
