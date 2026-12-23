module

public import FiveMinus.FlatInsertion

@[expose] public section

/-! Planarity and size of the actual insertion produced by filling a hole. -/

noncomputable section
namespace FiveMinus
open Finset SimpleGraph
open scoped Classical

universe u
variable {k a l : ℕ} {H : SimpleGraph (Fin k)} {K : SimpleGraph Certificate.Rim}
variable {W : Type u} [Fintype W]

private theorem flatPairsComp {A B C : Type*} (f : A → B) (g : B → C) (s : Finset (Sym2 A)) :
    pairs g (pairs f s) = pairs (g ∘ f) s := by
  simp [pairs, image_image, Function.comp_def, Sym2.map_map]

private theorem flatPairsUnion {A B : Type*} (f : A → B) (s t : Finset (Sym2 A)) :
    pairs f (s ∪ t) = pairs f s ∪ pairs f t := by
  simp [pairs, image_union]

private theorem mem_flatPairsUnion {A B : Type*} [DecidableEq (Sym2 A)] (f : A → B)
    (s t : Finset (Sym2 A)) (e : Sym2 B) :
    e ∈ pairs f (s ∪ t) ↔ e ∈ pairs f s ∨ e ∈ pairs f t := by
  simp only [mem_pairs, mem_union]
  constructor
  · rintro ⟨a, ha | ha, he⟩
    · exact .inl ⟨a, ha, he⟩
    · exact .inr ⟨a, ha, he⟩
  · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
    · exact ⟨a, .inl ha, he⟩
    · exact ⟨a, .inr ha, he⟩

private theorem flatPairsEmpty {A B : Type*} (f : A → B) : pairs f ∅ = ∅ := by
  simp [pairs]

private theorem flatPairsCard {A B : Type*} (f : A → B) (s : Finset (Sym2 A)) :
    (pairs f s).card ≤ s.card := card_image_le

private theorem flatCardUnion {A : Type*} {s t r : Finset A}
    (h : ∀ i ∈ r, i ∈ s ∨ i ∈ t) : r.card ≤ s.card + t.card :=
  (card_le_card fun _ hi => mem_union.mpr (h _ hi)).trans (card_union_le _ _)

private theorem mem_component_image {A U : Type*} [Fintype A] {s : Finset (Sym2 A)} {x y : A ⊕ U}
    (h : s(x,y) ∈ pairs Sum.inl s) (hne : x ≠ y) :
    s(x,y) ∈ pairs Sum.inl (components s).edgeFinset := by
  obtain ⟨e, he, hxy⟩ := (mem_pairs _ _ _).mp h
  refine (mem_pairs _ _ _).mpr ⟨e, ?_, hxy⟩
  induction e using Sym2.ind with
  | mk i j =>
    have hij : i ≠ j := by
      intro h
      rw [h] at hxy
      exact hne ((Sym2.eq_iff.mp (show s(Sum.inl j, Sum.inl j) = s(x,y) from hxy)).elim
        (fun e => e.1.symm.trans e.2) (fun e => e.2.symm.trans e.1))
    have hadj : (components s).Adj i j := ⟨he, hij⟩
    exact mem_edgeFinset.mpr hadj

namespace RimExterior

variable (E : RimExterior k K (Fin k ⊕ Fin a)) (o : Outside H W)

/-- The constraint graph obtained by combining the old exterior with the part retained
outside the inner hole. -/
def flatExteriorGraph : SimpleGraph (W ⊕ Fin a) :=
  components (pairs Sum.inl o.G.edgeFinset ∪ pairs o.joinMap E.outside.neqs)

def flatBoundary : Certificate.Rim → W ⊕ Fin a := o.joinMap ∘ E.inner

private theorem flatJoined_le (he : E.outside.eqs = ∅) (t : Certificate.Test) :
    o.joined (E.composeInsertion t.insertion) ≤
      (t.joined (E.flatExteriorGraph o) (E.flatBoundary o)).comap
        (Equiv.sumAssoc W (Fin a) (Fin t.order)).symm := by
  let f := (Equiv.sumAssoc W (Fin a) (Fin t.order)).symm
  have h₁ : (f : W ⊕ (Fin a ⊕ Fin t.order) → _) ∘ Sum.inl =
      Sum.inl ∘ (Sum.inl : W → W ⊕ Fin a) := rfl
  have h₂ : (f : W ⊕ (Fin a ⊕ Fin t.order) → _) ∘
      o.joinMap ∘ Equiv.sumAssoc (Fin k) (Fin a) (Fin t.order) ∘ Sum.inl =
      Sum.inl ∘ (o.joinMap : Fin k ⊕ Fin a → W ⊕ Fin a) := by
    funext x
    cases x <;> rfl
  have h₃ : (f : W ⊕ (Fin a ⊕ Fin t.order) → _) ∘
      o.joinMap ∘ Equiv.sumAssoc (Fin k) (Fin a) (Fin t.order) ∘ E.joinMap =
      Sum.map (E.flatBoundary o) id := by
    funext x
    rcases x with i | j
    · change f (o.joinMap (Equiv.sumAssoc (Fin k) (Fin a) (Fin t.order) (.inl (E.inner i)))) =
        .inl (o.joinMap (E.inner i))
      cases E.inner i <;> rfl
    · rfl
  intro x y hxy
  have hfne : f x ≠ f y := fun h => hxy.ne (f.injective h)
  have hmem : s(x,y) ∈ o.joinEq (E.composeInsertion t.insertion) ∪
      o.joinNe (E.composeInsertion t.insertion) := by
    simpa only [Sym2.toRel_prop, Finset.mem_coe, mem_union] using hxy.1
  have hfmem : s(f x,f y) ∈ pairs f (o.joinEq (E.composeInsertion t.insertion) ∪
      o.joinNe (E.composeInsertion t.insertion)) := (mem_pairs _ _ _).mpr ⟨s(x,y), hmem, rfl⟩
  simp only [Outside.joinEq, Outside.joinNe, RimExterior.composeInsertion, RimExterior.compose,
    he, flatPairsEmpty, empty_union, mem_flatPairsUnion, flatPairsComp, Function.comp_assoc,
    h₁, h₂, h₃] at hfmem
  refine ⟨?_, hfne⟩
  simp only [Sym2.toRel_prop, Finset.mem_coe, mem_union]
  rcases hfmem with ha | ha
  · exact .inr ((mem_flatPairsUnion _ _ _ _).mpr (.inl ha))
  · rcases ha with hb | hb
    · apply Or.inl
      apply mem_component_image (hne := hfne)
      simpa only [flatExteriorGraph, mem_flatPairsUnion, flatPairsComp] using
        (Or.inl hb : _ ∨ s(f x,f y) ∈ pairs (Sum.inl ∘ o.joinMap) E.outside.neqs)
    · rcases hb with hb | hb
      · apply Or.inl
        apply mem_component_image (hne := hfne)
        simpa only [flatExteriorGraph, mem_flatPairsUnion, flatPairsComp] using
          (Or.inr hb : s(f x,f y) ∈ pairs (Sum.inl ∘ Sum.inl) o.G.edgeFinset ∨ _)
      · exact .inr ((mem_flatPairsUnion _ _ _ _).mpr (.inr hb))

theorem flatJoined_planar (he : E.outside.eqs = ∅) (t : Certificate.Test) (ht : t.valid = true)
    (B : Book.Frame.{u} (E.flatExteriorGraph o) (E.flatBoundary o)) (closed : ContractionClosed.{u}) :
    (o.joined (E.composeInsertion t.insertion)).IsPlanar :=
  ((t.joined_planar ht B closed).comap
    (Equiv.sumAssoc W (Fin a) (Fin t.order)).symm.toEmbedding).mono (E.flatJoined_le o he t)

theorem flatCompose_fits (t : Certificate.Test)
    (hv : k + a + t.order ≤ l) (he : E.outside.neqs.card + t.insertion.neqs.card ≤ 3 * l) :
    (E.composeInsertion t.insertion).fill.Fits l where
  vertices := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Nat.add_assoc] using hv
  edges := by
    simp only [Insert.fill, RimExterior.composeInsertion, RimExterior.compose]
    apply (flatPairsCard _ _).trans
    calc
      _ ≤ (pairs (Sum.inl : Fin k ⊕ Fin a → _) E.outside.neqs).card +
          (pairs E.joinMap t.insertion.neqs).card := by
        apply flatCardUnion
        intro i hi
        simpa only [mem_union] using hi
      _ ≤ 3 * l := (add_le_add (flatPairsCard _ _) (flatPairsCard _ _)).trans he

/-- A legal filling of the inner hole gives a numbered replacement on the original rim. -/
def flatReplacement {n : ℕ} (he : E.outside.eqs = ∅) (t : Certificate.Test) (ht : t.valid = true)
    (B : Book.Frame.{u} (E.flatExteriorGraph o) (E.flatBoundary o)) (closed : ContractionClosed.{u})
    (hnc : (E.composeInsertion t.insertion).fill.NoCrossing)
    (hfit : (E.composeInsertion t.insertion).fill.Fits l)
    (hsize : Fintype.card W + (a + t.order) < n) : Replacement o l n where
  m := a + t.order
  p := (E.composeInsertion t.insertion).relabelInterior finSumFinEquiv
  size := hsize
  plan := by
    rw [Outside.joined_relabelInterior]
    exact (E.flatJoined_planar o he t ht B closed).comap
      (Equiv.sumCongr (Equiv.refl W) finSumFinEquiv).symm.toEmbedding
  nc := Filling.noCrossing_relabel _ ((Equiv.refl _).sumCongr finSumFinEquiv) hnc
  fits := Filling.fits_relabel _ ((Equiv.refl _).sumCongr finSumFinEquiv) hfit

theorem flatReplacement_vector {n : ℕ} (he : E.outside.eqs = ∅) (t : Certificate.Test)
    (ht : t.valid = true) (B : Book.Frame.{u} (E.flatExteriorGraph o) (E.flatBoundary o))
    (closed : ContractionClosed.{u}) (hnc : (E.composeInsertion t.insertion).fill.NoCrossing)
    (hfit : (E.composeInsertion t.insertion).fill.Fits l) (hsize : Fintype.card W + (a + t.order) < n)
    (hrim : E.outside.rim = Sum.inl) :
    (E.flatReplacement o he t ht B closed hnc hfit hsize).word.vector =
      E.glue H (t.insertion.fill.projectedVector K) := by
  let R := E.flatReplacement o he t ht B closed hnc hfit hsize
  change (R.p.fill.word H R.nc R.fits).vector = _
  rw [← R.p.fill.projectedVector_eq_word H R.nc R.fits]
  change (((E.composeInsertion t.insertion).fill).relabel
    ((Equiv.refl _).sumCongr finSumFinEquiv)).projectedVector H = _
  rw [Filling.projectedVector_relabel, t.insertion.fill.projectedVector_eq_word K
    (t.insertion_noncrossing ht) (t.insertion_fits ht (le_refl 15)),
    E.glue_word_insertion H _ hrim]

end RimExterior
end FiveMinus
