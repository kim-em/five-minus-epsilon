module

public import FiveMinus.StarGlueFrame
public import FiveMinus.TestFits

@[expose] public section

/-! Compose an inner replacement with an ordinary annulus. -/

noncomputable section
namespace FiveMinus

open Finset SimpleGraph
open scoped Classical

universe u
variable {k j a m l l' n n' : ℕ} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin j)}
variable {W : Type u} [Fintype W] {U : Type}
variable {α β γ : Type*}

private theorem pairs_compose (f : α → β) (g : β → γ) (s : Finset (Sym2 α)) :
    pairs g (pairs f s) = pairs (g ∘ f) s := by
  simp [pairs, image_image, Function.comp_def, Sym2.map_map]

private theorem pairs_union [DecidableEq (Sym2 α)] [DecidableEq (Sym2 β)]
    (f : α → β) (s t : Finset (Sym2 α)) : pairs f (s ∪ t) = pairs f s ∪ pairs f t := by
  ext e
  simp only [mem_pairs, mem_union]
  aesop

private theorem pairs_empty (f : α → β) : pairs f ∅ = ∅ := by simp [pairs]

private theorem pair_preimage_ne {f : α → β} {x y : α} {a b : β}
    (h : s(x,y).map f = s(a,b)) (hne : a ≠ b) : x ≠ y := by
  intro e
  exact hne (Sym2.mk_isDiag_iff.mp (h ▸ Sym2.mk_isDiag_iff.mpr (congrArg f e)))

namespace Outside

variable (o : Outside H W)

/-- The insertion constraint graph embeds in its joined graph when the exterior rim labels
are distinct. -/
theorem insertionNet_planar (hinj : Function.Injective o.b) (p : Insert k U)
    (hplan : (o.joined p).IsPlanar) : p.fill.net.IsPlanar := by
  let f : Fin k ⊕ U ↪ W ⊕ U :=
    ⟨o.joinMap, Sum.map_injective.mpr ⟨hinj, Function.injective_id⟩⟩
  apply (hplan.comap f).mono
  intro x y hxy
  have h := hxy.1
  simp only [Insert.fill, Sym2.ToRel, Finset.mem_coe, mem_union] at h
  refine ⟨?_, f.injective.ne hxy.ne⟩
  simp only [Sym2.ToRel, Finset.mem_coe, joinEq, joinNe, mem_union]
  rcases h with h | h
  · exact Or.inl ((mem_pairs _ _ _).mpr ⟨_, h, rfl⟩)
  · exact Or.inr (Or.inr ((mem_pairs _ _ _).mpr ⟨_, h, rfl⟩))

end Outside

namespace RimExterior

variable (E : RimExterior k K (Fin k ⊕ Fin a)) (o : Outside H W)

/-- The exterior for the inner rim, with the old exterior and annulus both retained. -/
def annularOutside (ho : Function.Injective o.b) (hi : Function.Injective E.inner) :
    Outside K (W ⊕ Fin a) where
  G := o.G.map Sum.inl ⊔ (components E.outside.neqs).map o.joinMap
  b := o.joinMap ∘ E.inner
  proper := by
    intro i j h
    have ho' : Function.Injective (o.joinMap (U := Fin a)) :=
      Sum.map_injective.mpr ⟨ho, Function.injective_id⟩
    exact Or.inr ⟨ho'.ne (hi.ne h.ne), E.inner i, E.inner j,
      ⟨E.innerEdges h, hi.ne h.ne⟩, rfl, rfl⟩

private theorem composeInsertion_joined_le (he : E.outside.eqs = ∅)
    (ho : Function.Injective o.b) (hi : Function.Injective E.inner) (p : Insert j U) :
    o.joined (E.composeInsertion p) ≤ ((E.annularOutside o ho hi).joined p).comap
      (Equiv.sumAssoc W (Fin a) U).symm := by
  let f := (Equiv.sumAssoc W (Fin a) U).symm
  let O := E.annularOutside o ho hi
  have h₁ : (f : W ⊕ (Fin a ⊕ U) → _) ∘ Sum.inl = Sum.inl ∘ (Sum.inl : W → W ⊕ Fin a) := rfl
  have h₂ : (f : W ⊕ (Fin a ⊕ U) → _) ∘ o.joinMap ∘ Equiv.sumAssoc (Fin k) (Fin a) U ∘
      Sum.inl = Sum.inl ∘ (o.joinMap : Fin k ⊕ Fin a → W ⊕ Fin a) := by
    funext x
    cases x <;> rfl
  have h₃ : (f : W ⊕ (Fin a ⊕ U) → _) ∘ o.joinMap ∘ Equiv.sumAssoc (Fin k) (Fin a) U ∘
      E.joinMap = O.joinMap := by
    funext x
    rcases x with i | j
    · change f (o.joinMap (Equiv.sumAssoc (Fin k) (Fin a) U (.inl (E.inner i)))) =
        .inl (o.joinMap (E.inner i))
      cases E.inner i <;> rfl
    · rfl
  intro x y hxy
  have hfne : f x ≠ f y := f.injective.ne hxy.ne
  have hmem : s(x,y) ∈ o.joinEq (E.composeInsertion p) ∪ o.joinNe (E.composeInsertion p) := by
    simpa only [Sym2.ToRel, Finset.mem_coe, mem_union] using hxy.1
  have hfmem : s(f x,f y) ∈ pairs f (o.joinEq (E.composeInsertion p) ∪
      o.joinNe (E.composeInsertion p)) := (mem_pairs _ _ _).mpr ⟨s(x,y), hmem, rfl⟩
  simp only [Outside.joinEq, Outside.joinNe, composeInsertion, compose, he, pairs_empty,
    empty_union] at hfmem
  simp only [pairs_union, pairs_compose, h₁, h₂, h₃, mem_union] at hfmem
  change (O.joined p).Adj (f x) (f y)
  refine ⟨?_, hfne⟩
  simp only [Sym2.ToRel, Finset.mem_coe, Outside.joinEq, Outside.joinNe, mem_union]
  rcases hfmem with he | hg | ha | hn
  · exact Or.inl he
  · refine Or.inr (Or.inl ?_)
    rw [← pairs_compose] at hg
    obtain ⟨e, he, heq⟩ := (mem_pairs _ _ _).mp hg
    refine (mem_pairs _ _ _).mpr ⟨e, ?_, heq⟩
    induction e using Sym2.ind with
    | mk w z =>
      have hh := pairs_map_adj (Sum.inl : W → _) he (pair_preimage_ne heq hfne)
      obtain ⟨ne, i, j, hij, heq⟩ := hh
      have he' : (o.G.map Sum.inl).Adj w z := ⟨ne, i, j, mem_edgeFinset.mp hij.1, heq⟩
      exact mem_edgeFinset.mpr (Or.inl he' : O.G.Adj w z)
  · refine Or.inr (Or.inl ?_)
    rw [← pairs_compose] at ha
    obtain ⟨e, he, heq⟩ := (mem_pairs _ _ _).mp ha
    refine (mem_pairs _ _ _).mpr ⟨e, ?_, heq⟩
    induction e using Sym2.ind with
    | mk w z =>
      exact mem_edgeFinset.mpr
        (Or.inr (pairs_map_adj _ he (pair_preimage_ne heq hfne)) : O.G.Adj w z)
  · exact Or.inr (Or.inr hn)

theorem composeInsertion_planar (he : E.outside.eqs = ∅) (ho : Function.Injective o.b)
    (hi : Function.Injective E.inner) (p : Insert j U)
    (hp : ((E.annularOutside o ho hi).joined p).IsPlanar) :
    (o.joined (E.composeInsertion p)).IsPlanar :=
  (hp.comap (Equiv.sumAssoc W (Fin a) U).symm.toEmbedding).mono
    (E.composeInsertion_joined_le o he ho hi p)

/-- A replacement for the inner rim yields a numbered replacement for the outer rim. -/
def composeReplacement (he : E.outside.eqs = ∅) (ho : Function.Injective o.b)
    (hi : Function.Injective E.inner) (eu : EulerBound.{0}) (hk : 3 ≤ k)
    (hfit : 4 * (k + m) ≤ 3 * l) (hbelow : n' ≤ n) (hbudget : n' ≤ Fintype.card W + m)
    (R : Replacement (E.annularOutside o ho hi) l' n')
    (hnc : (E.composeInsertion R.p).fill.NoCrossing) : Replacement o l n := by
  have hsmall : Fintype.card W + (a + R.m) < n' := by
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_assoc] using R.size
  have hplan := E.composeInsertion_planar o he ho hi R.p R.plan
  have hfits : (E.composeInsertion R.p).fill.Fits l := by
    apply Filling.fits_net _ (o.insertionNet_planar ho _ hplan) eu
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
  refine ⟨a + R.m, (E.composeInsertion R.p).relabelInterior finSumFinEquiv,
    hsmall.trans_le hbelow, ?_, ?_, ?_⟩
  · rw [Outside.joined_relabelInterior]
    exact hplan.comap (Equiv.sumCongr (Equiv.refl W) finSumFinEquiv).symm.toEmbedding
  · exact Filling.noCrossing_relabel _ ((Equiv.refl _).sumCongr finSumFinEquiv) hnc
  · exact Filling.fits_relabel _ ((Equiv.refl _).sumCongr finSumFinEquiv) hfits

/-- Every admissible inner replacement contributes its actual composed vector to the
outer replacement cone. -/
theorem composeReplacement_mem (hrim : E.outside.rim = Sum.inl) (he : E.outside.eqs = ∅)
    (ho : Function.Injective o.b) (hi : Function.Injective E.inner) (eu : EulerBound.{0}) (hk : 3 ≤ k)
    (hfit : 4 * (k + m) ≤ 3 * l) (hbelow : n' ≤ n) (hbudget : n' ≤ Fintype.card W + m)
    (R : Replacement (E.annularOutside o ho hi) l' n')
    (hnc : (E.composeInsertion R.p).fill.NoCrossing) :
    (E.compose R.p).projectedVector H ∈ replacementCone o l n := by
  let T := E.composeReplacement o he ho hi eu hk hfit hbelow hbudget R hnc
  have hvec : T.word.vector = (E.compose R.p).projectedVector H := by
    rw [Replacement.word, ← Filling.projectedVector_eq_word]
    change (((E.composeInsertion R.p).fill).relabel
      ((Equiv.refl _).sumCongr finSumFinEquiv)).projectedVector H = _
    rw [Filling.projectedVector_relabel, E.composeInsertion_fill R.p hrim, Filling.projectedVector_relabel]
  exact hvec ▸ T.mem_replacementCone

end RimExterior
end FiveMinus
