module

public import FiveMinus.StarBoundary
public import FiveMinus.Subinsert

@[expose] public section

/-! Renumber a named rooted test with consecutive interior labels. -/

noncomputable section
namespace FiveMinus

open Finset SimpleGraph
open scoped Classical

variable {k m l : ℕ} {A B C Q : Type*}

private theorem pair_comp (f : A → B) (g : B → C) (s : Finset (Sym2 A)) :
    pairs g (pairs f s) = pairs (g ∘ f) s := by
  simp [pairs, image_image, Function.comp_def, Sym2.map_map]

private theorem pair_union (f : A → B) (S T : Finset (Sym2 A)) :
    pairs f (S ∪ T) = pairs f S ∪ pairs f T := image_union _ _

private theorem pair_undo (e : A ≃ B) (S : Finset (Sym2 A)) :
    pairs e.symm (pairs e S) = S := by
  rw [pair_comp, show (e.symm : B → A) ∘ e = id by ext x; simp]
  simp [pairs, Sym2.map_id]

namespace Filling

/-- Relabel all names in a filling along an equivalence. -/
def relabel (t : Filling (Fin k) A) (e : A ≃ B) : Filling (Fin k) B :=
  ⟨e ∘ t.rim, pairs e t.eqs, pairs e t.neqs⟩

private theorem allows_relabel (t : Filling (Fin k) A) (e : A ≃ B) (c : Fin k → Q) (f : B → Q) :
    (t.relabel e).Allows c f ↔ t.Allows c (f ∘ e) := by
  simp only [Allows, relabel, Function.comp_apply, matches_pairs, avoids_pairs]

theorem count_relabel (t : Filling (Fin k) A) (e : A ≃ B) (c : Fin k → Q) :
    (t.relabel e).count c = t.count c := by
  apply Nat.card_congr
  refine ⟨fun f => ⟨f.val ∘ e, (t.allows_relabel e c f.val).mp f.property⟩,
    fun f => ⟨f.val ∘ e.symm, (t.allows_relabel e c _).mpr ?_⟩, ?_, ?_⟩
  · simpa [Function.comp_def] using f.property
  · intro f; apply Subtype.ext; funext x; simp
  · intro f; apply Subtype.ext; funext x; simp

theorem projectedVector_relabel [Finite A] [Finite B] (t : Filling (Fin k) A) (e : A ≃ B)
    (H : SimpleGraph (Fin k)) : (t.relabel e).projectedVector H = t.projectedVector H :=
  Filling.projectedVector_eq_of_counts _ _ _ (fun _ _ c _ => t.count_relabel e c)

theorem fits_relabel [Finite A] [Finite B] (t : Filling (Fin k) A) (e : A ≃ B) (h : t.Fits l) :
    (t.relabel e).Fits l := by
  constructor
  · rw [← Nat.card_congr e]; exact h.vertices
  · change (pairs e t.neqs).card ≤ 3 * l
    rw [show (pairs e t.neqs).card = t.neqs.card from pairs_card e.toEmbedding t.neqs]
    exact h.edges

theorem noCrossing_relabel (t : Filling (Fin k) A) (e : A ≃ B) (h : t.NoCrossing) :
    (t.relabel e).NoCrossing := by
  intro S hS i j a b hij hja hab hia hjb
  let R := pairs e.symm S
  have hR : R ∈ t.neqs.powerset := by
    have hs := pairs_mono e.symm (mem_powerset.mp hS)
    change R ⊆ pairs e.symm (pairs e t.neqs) at hs
    exact mem_powerset.mpr (by rwa [pair_undo] at hs)
  have hback : pairs e R = S := pair_undo e.symm S
  have heq (x y : Fin k) :
      (t.relabel e).links S x = (t.relabel e).links S y ↔ t.links R x = t.links R y := by
    change (components (pairs e t.eqs ∪ S)).connectedComponentMk (e (t.rim x)) =
      (components (pairs e t.eqs ∪ S)).connectedComponentMk (e (t.rim y)) ↔ _
    rw [← hback, ← pair_union]
    exact map_link e.toEmbedding _ _ _
  exact (heq i j).mpr (h _ hR hij hja hab ((heq i a).mp hia) ((heq j b).mp hjb))

end Filling

/-- Changing the interior labels leaves the rim labels fixed. -/
def Insert.relabelInterior {U U' : Type} (p : Insert k U) (e : U ≃ U') : Insert k U' :=
  ⟨pairs (Sum.map id e) p.eqs, pairs (Sum.map id e) p.neqs⟩

private theorem components_relabel (e : A ≃ B) (s : Finset (Sym2 A)) :
    components (pairs e s) = (components s).comap e.symm := by
  ext x y
  change (s(x,y) ∈ pairs e s ∧ x ≠ y) ↔
    s(e.symm x,e.symm y) ∈ s ∧ e.symm x ≠ e.symm y
  have he : s(x,y) ∈ pairs e s ↔ s(e.symm x,e.symm y) ∈ s := by
    constructor
    · rintro h
      obtain ⟨q, hq, hxy⟩ := (mem_pairs _ _ _).mp h
      have eq : q = s(e.symm x,e.symm y) := (Sym2.map.injective e.injective) (by simpa using hxy)
      exact eq ▸ hq
    · intro h
      exact (mem_pairs _ _ _).mpr ⟨s(e.symm x,e.symm y), h, by simp⟩
  rw [he, e.symm.injective.ne_iff]

namespace Outside

universe u
variable {W : Type u} [Fintype W] {H : SimpleGraph (Fin k)}

/-- Relabelling the interior transports the joined graph by the corresponding equivalence. -/
theorem joined_relabelInterior {U U' : Type} (o : Outside H W) (p : Insert k U) (e : U ≃ U') :
    o.joined (p.relabelInterior e) =
      (o.joined p).comap (Equiv.sumCongr (Equiv.refl W) e).symm := by
  let E := Equiv.sumCongr (Equiv.refl W) e
  have hm : (o.joinMap : Fin k ⊕ U' → W ⊕ U') ∘ Sum.map id e = E ∘ o.joinMap := by
    funext x
    cases x <;> rfl
  have hl : E ∘ Sum.inl = (Sum.inl : W → W ⊕ U') := rfl
  let _ : DecidableEq (W ⊕ U) := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (W ⊕ U') := fun a b => Classical.propDecidable (a = b)
  change components (o.joinEq (p.relabelInterior e) ∪ o.joinNe (p.relabelInterior e)) =
    (components (o.joinEq p ∪ o.joinNe p)).comap E.symm
  rw [← components_relabel E, pair_union]
  simp only [Outside.joinEq, Outside.joinNe, Insert.relabelInterior, pair_comp, hm]
  apply congrArg components
  ext q
  simp only [mem_union]
  refine or_congr Iff.rfl ?_
  rw [← hl, ← pair_comp, ← pair_comp]
  let _ : DecidableEq (W ⊕ U) := fun a b => instDecidableEqSum a b
  constructor
  · rintro (h | h)
    · obtain ⟨z, hz, hq⟩ := (mem_pairs _ _ _).mp h
      exact (mem_pairs _ _ _).mpr ⟨z, mem_union_left _ hz, hq⟩
    · obtain ⟨z, hz, hq⟩ := (mem_pairs _ _ _).mp h
      exact (mem_pairs _ _ _).mpr ⟨z, mem_union_right _ hz, hq⟩
  · rintro h
    obtain ⟨z, hz, hq⟩ := (mem_pairs _ _ _).mp h
    rcases mem_union.mp hz with hz | hz
    · exact Or.inl ((mem_pairs _ _ _).mpr ⟨z, hz, hq⟩)
    · exact Or.inr ((mem_pairs _ _ _).mpr ⟨z, hz, hq⟩)

end Outside

namespace NamedTest

variable (t : NamedTest (Fin k ⊕ Fin m))

/-- The still-live interior names of a rooted test. -/
def interiorNames : Finset (Fin m) := univ.filter fun i => Sum.inr i ∈ t.live

abbrev Interior := ↥t.interiorNames

/-- The live names with the rim explicitly separated from the interior. -/
def rimSumEquiv : Fin k ⊕ t.Interior ≃ t.Alive Sum.inl where
  toFun := Sum.elim (fun i => ⟨.inl i, t.rim_support Sum.inl i⟩)
    (fun i => ⟨.inr i.val, t.live_support Sum.inl (mem_filter.mp i.property).2⟩)
  invFun x := by
    rcases x with ⟨i | i, h⟩
    · exact .inl i
    · have hi : Sum.inr i ∈ t.live := (mem_union.mp h).resolve_right (by simp)
      exact .inr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i | i, h⟩ <;> rfl

/-- Replace the live interior subtype by an initial segment of natural numbers. -/
def numbering : (Fin k ⊕ Fin (Fintype.card t.Interior)) ≃ t.Alive Sum.inl :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin t.Interior).symm).trans t.rimSumEquiv

@[simp] theorem numbering_inl (i : Fin k) : (t.numbering (.inl i)).val = .inl i := rfl

@[simp] theorem numbering_inr (i : Fin (Fintype.card t.Interior)) :
    (t.numbering (.inr i)).val = .inr ((Fintype.equivFin t.Interior).symm i).val := rfl

/-- The renumbered equality and inequality constraints. -/
def numbered : Insert k (Fin (Fintype.card t.Interior)) :=
  ⟨pairs t.numbering.symm (t.filling Sum.inl).eqs, pairs t.numbering.symm (t.filling Sum.inl).neqs⟩

theorem numbered_fill : t.numbered.fill = (t.filling Sum.inl).relabel t.numbering.symm := by
  unfold numbered Insert.fill Filling.relabel
  rfl

theorem numbered_vector (H : SimpleGraph (Fin k)) :
    t.numbered.fill.projectedVector H = t.boundaryVector Sum.inl H := by
  rw [t.numbered_fill, Filling.projectedVector_relabel]

/-- Renumbering does not affect the bounds on fillings or the noncrossing condition. -/
theorem numbered_noCrossing (h : (t.filling Sum.inl).NoCrossing) : t.numbered.fill.NoCrossing :=
  t.numbered_fill ▸ (t.filling Sum.inl).noCrossing_relabel t.numbering.symm h

theorem numbered_fits (h : (t.filling Sum.inl).Fits l) : t.numbered.fill.Fits l :=
  t.numbered_fill ▸ (t.filling Sum.inl).fits_relabel t.numbering.symm h

/-- The same insertion on the original live interior subtype, before numbering. -/
def unindexed : Insert k t.Interior :=
  ⟨pairs t.rimSumEquiv.symm (t.filling Sum.inl).eqs, pairs t.rimSumEquiv.symm (t.filling Sum.inl).neqs⟩

theorem numbered_eq_relabel : t.numbered = t.unindexed.relabelInterior (Fintype.equivFin t.Interior) := by
  simp only [numbered, unindexed, Insert.relabelInterior, pair_comp]
  rfl

/-- Planarity of the joined test is preserved when its live vertices are numbered. -/
theorem numbered_planar {W : Type*} [Fintype W] {H : SimpleGraph (Fin k)} (o : Outside H W)
    (hplan : (o.joined t.unindexed).IsPlanar) : (o.joined t.numbered).IsPlanar := by
  rw [t.numbered_eq_relabel, o.joined_relabelInterior]
  exact hplan.comap ((Equiv.refl W).sumCongr (Fintype.equivFin t.Interior)).symm.toEmbedding

end NamedTest
end FiveMinus
