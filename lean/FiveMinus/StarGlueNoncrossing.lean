module

public import FiveMinus.StarGlueReplacement

@[expose] public section

/-! In an equality trace, a filling can be replaced by the consecutive-member forest
of its inner boundary partition. -/

noncomputable section
namespace FiveMinus

open Finset SimpleGraph
open scoped Classical

variable {k j : ℕ} {K : SimpleGraph (Fin j)} {W : Type*} {U : Type}

namespace RimIndex

variable {J : SimpleGraph (Fin j)} (i : RimIndex J)

theorem forest_unique_right ⦃a b c : Fin j⦄ (hac : a < c) (hbc : b < c)
    (ha : i.forest.Adj a c) (hb : i.forest.Adj b c) : a = b := by
  have ha' : i.successive a c := ha.resolve_right (fun h => hac.not_gt h.1)
  have hb' : i.successive b c := hb.resolve_right (fun h => hbc.not_gt h.1)
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (ha'.2.2 b hab hbc (i.val.val.trans ha'.2.1 (i.val.val.symm hb'.2.1))).elim
  · exact hab
  · exact (hb'.2.2 a hab hac (i.val.val.trans hb'.2.1 (i.val.val.symm ha'.2.1))).elim

theorem forest_unique_left ⦃a b c : Fin j⦄ (hab : a < b) (hac : a < c)
    (hb : i.forest.Adj a b) (hc : i.forest.Adj a c) : b = c := by
  have hb' : i.successive a b := hb.resolve_right (fun h => hab.not_gt h.1)
  have hc' : i.successive a c := hc.resolve_right (fun h => hac.not_gt h.1)
  rcases lt_trichotomy b c with hbc | hbc | hbc
  · exact (hc'.2.2 b hab hbc hb'.2.1).elim
  · exact hbc
  · exact (hb'.2.2 c hac hbc hc'.2.1).elim

end RimIndex

private theorem matches_union {A Q : Type*} [DecidableEq (Sym2 A)]
    (s t : Finset (Sym2 A)) (f : A → Q) :
    Matches (s ∪ t) f ↔ Matches s f ∧ Matches t f := by
  simp only [Matches, mem_union]
  exact ⟨fun h => ⟨fun _ he => h _ (Or.inl he), fun _ he => h _ (Or.inr he)⟩,
    fun ⟨hs, ht⟩ _ h => h.elim (hs _) (ht _)⟩

namespace RimExterior

variable (E : RimExterior k K W)

/-- The geometric condition needed on the annulus: attaching a chord forest with at most
one earlier and at most one later neighbour per vertex preserves the outer boundary order. -/
def ForestAttachmentsCrossFree : Prop :=
  ∀ F : SimpleGraph (Fin j), Chords F →
    (∀ ⦃a b c⦄, a < c → b < c → F.Adj a c → F.Adj b c → a = b) →
    (∀ ⦃a b c⦄, a < b → a < c → F.Adj a b → F.Adj a c → b = c) →
    CrossFree (components E.outside.neqs ⊔ F.map E.inner) E.outside.rim

private theorem traceMap_forest (s : Finset (Sym2 W)) (t : Finset (Sym2 (Fin j ⊕ U)))
    (i : RimIndex (⊥ : SimpleGraph (Fin j)))
    (ht : ∀ a b, i.val.val.r a b ↔ traceMap t Sum.inl a = traceMap t Sum.inl b)
    (x y : W) :
    traceMap (pairs Sum.inl s ∪ pairs E.joinMap t) Sum.inl x =
      traceMap (pairs Sum.inl s ∪ pairs E.joinMap t) Sum.inl y ↔
    traceMap (s ∪ pairs E.inner i.forest.edgeFinset) id x =
      traceMap (s ∪ pairs E.inner i.forest.edgeFinset) id y := by
  let S := pairs (Sum.inl : W → W ⊕ U) s ∪ pairs E.joinMap t
  let T := s ∪ pairs E.inner i.forest.edgeFinset
  change traceMap S Sum.inl x = traceMap S Sum.inl y ↔ traceMap T id x = traceMap T id y
  constructor
  · intro h
    let f := (components T).connectedComponentMk
    have hf : Matches T f := componentMatches T
    have hs := (matches_union _ _ _).mp hf
    have hforest : i.agrees (f ∘ E.inner) :=
      (i.matches_forest _).mp ((matches_pairs _ _ _).mp hs.2)
    have hcompat : Compatible (traceMap t Sum.inl) (f ∘ E.inner) :=
      fun a b hab => hforest a b ((ht a b).mpr hab)
    let g (v : Fin j ⊕ U) := extendFree (traceMap t Sum.inl) (f ∘ E.inner)
      (fun _ => f x) ((components t).connectedComponentMk v)
    have hg (a : Fin j) : g (Sum.inl a) = f (E.inner a) :=
      extendFree_apply hcompat _ a
    have hgt : Matches t g := (matches_iff _ _).mpr fun _ _ e =>
      congrArg (extendFree (traceMap t Sum.inl) (f ∘ E.inner) (fun _ => f x))
        (ConnectedComponent.connectedComponentMk_eq_of_adj e)
    let F : W ⊕ U → (components T).ConnectedComponent := Sum.elim f (g ∘ Sum.inr)
    have hF : F ∘ E.joinMap = g := by
      funext v
      rcases v with a | u
      · exact (hg a).symm
      · rfl
    have hFS : Matches S F := (matches_union _ _ _).mpr
      ⟨(matches_pairs _ _ _).mpr hs.1, (matches_pairs _ _ _).mpr (hF.symm ▸ hgt)⟩
    exact hFS.descend h
  · intro h
    let F := (components S).connectedComponentMk
    have hS : Matches S F := componentMatches S
    have hs := (matches_union _ _ _).mp hS
    have hT : Matches T (F ∘ Sum.inl) := by
      refine (matches_union _ _ _).mpr ⟨(matches_pairs _ _ _).mp hs.1, ?_⟩
      apply (matches_pairs _ _ _).mpr
      apply (i.matches_forest _).mpr
      intro a b hab
      exact ((matches_pairs _ _ _).mp hs.2).descend ((ht a b).mp hab)
    exact hT.descend h

private theorem split_inequalities (p : Insert j U) {s : Finset (Sym2 (W ⊕ U))}
    (hs : s ⊆ (E.compose p).neqs) :
    let a := E.outside.neqs.filter (fun e => e.map Sum.inl ∈ s)
    let b := p.neqs.filter (fun e => e.map E.joinMap ∈ s)
    s = pairs Sum.inl a ∪ pairs E.joinMap b := by
  dsimp only
  ext e
  simp only [mem_union, mem_pairs, mem_filter]
  constructor
  · intro he
    have h := hs he
    simp only [compose, mem_union, mem_pairs] at h
    rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inl ⟨_, ⟨hv, he⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨hv, he⟩, rfl⟩
  · rintro (⟨v, ⟨_, hv⟩, rfl⟩ | ⟨v, ⟨_, hv⟩, rfl⟩) <;> exact hv

private theorem forestFilling_noCrossing (hgeo : E.ForestAttachmentsCrossFree)
    (i : RimIndex (⊥ : SimpleGraph (Fin j))) :
    (Filling.mk E.outside.rim (pairs E.inner i.forest.edgeFinset) E.outside.neqs).NoCrossing := by
  refine CrossFree.filling ⟨E.outside.rim, pairs E.inner i.forest.edgeFinset, E.outside.neqs⟩
    (hgeo i.forest i.chords i.forest_unique_right i.forest_unique_left) ?_
  intro x y h
  have hm := h.1
  simp only [Sym2.ToRel, Finset.mem_coe, mem_union] at hm
  rcases hm with ha | hb
  · obtain ⟨ne, a, b, hab, he⟩ := pairs_map_adj E.inner ha h.ne
    exact Or.inr ⟨ne, a, b, mem_edgeFinset.mp hab.1, he⟩
  · exact Or.inl ⟨hb, h.ne⟩

/-- Tests can be glued across an ordinary annulus once its forest attachments are
crossing-free. The boundary identification may use the same exterior vertex more than once. -/
theorem compose_noCrossing (he : E.outside.eqs = ∅) (hgeo : E.ForestAttachmentsCrossFree)
    (p : Insert j U) (hp : p.fill.NoCrossing) : (E.compose p).NoCrossing := by
  intro s hs x y z w hxy hyz hzw hxz hyw
  let a := E.outside.neqs.filter (fun e => e.map Sum.inl ∈ s)
  let b := p.neqs.filter (fun e => e.map E.joinMap ∈ s)
  have ha : a ∈ E.outside.neqs.powerset := mem_powerset.mpr (filter_subset _ _)
  have hb : b ∈ p.neqs.powerset := mem_powerset.mpr (filter_subset _ _)
  let i : RimIndex (⊥ : SimpleGraph (Fin j)) :=
    ⟨⟨p.fill.part b, hp b hb⟩, fun _ _ h => h.elim⟩
  let P : Filling (Fin k) W := ⟨E.outside.rim, pairs E.inner i.forest.edgeFinset, E.outside.neqs⟩
  have hsplit : s = pairs Sum.inl a ∪ pairs E.joinMap b := E.split_inequalities p (mem_powerset.mp hs)
  let S := (letI : DecidableEq (Fin j ⊕ U) := fun a b => Classical.propDecidable (a = b)
    p.eqs ∪ b)
  have hparts : S = p.eqs ∪ b := by
    ext e
    simp only [S, mem_union]
  have hinner (v u : Fin j) : i.val.val.r v u ↔
      traceMap (p.eqs ∪ b) Sum.inl v = traceMap (p.eqs ∪ b) Sum.inl u := by
    change traceMap S Sum.inl v = traceMap S Sum.inl u ↔ _
    rw [hparts]
  have htrace (v u : Fin k) :
      (E.compose p).links s v = (E.compose p).links s u ↔ P.links a v = P.links a u := by
    let L := pairs (Sum.inl : W → W ⊕ U) a ∪ pairs E.joinMap (p.eqs ∪ b)
    let R := a ∪ pairs E.inner i.forest.edgeFinset
    have hforest : traceMap L Sum.inl (E.outside.rim v) = traceMap L Sum.inl (E.outside.rim u) ↔
        traceMap R id (E.outside.rim v) = traceMap R id (E.outside.rim u) :=
      E.traceMap_forest a (p.eqs ∪ b) i hinner (E.outside.rim v) (E.outside.rim u)
    let _ : DecidableEq (W ⊕ U) := fun a b => Classical.propDecidable (a = b)
    have hleft : (E.compose p).eqs ∪ s = L := by
      rw [hsplit]
      ext e
      simp only [L, compose, he, mem_union, mem_pairs, notMem_empty, false_and, exists_false, false_or]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ha | ⟨v, hv, rfl⟩)
        · exact Or.inr ⟨_, Or.inl hv, rfl⟩
        · exact Or.inl ha
        · exact Or.inr ⟨_, Or.inr hv, rfl⟩
      · rintro (ha | ⟨v, hv | hv, rfl⟩)
        · exact Or.inr (Or.inl ha)
        · exact Or.inl ⟨_, hv, rfl⟩
        · exact Or.inr (Or.inr ⟨_, hv, rfl⟩)
    have hright : P.eqs ∪ a = R := by
      ext e
      simp only [P, R, mem_union, or_comm]
    change traceMap ((E.compose p).eqs ∪ s) (E.compose p).rim v =
        traceMap ((E.compose p).eqs ∪ s) (E.compose p).rim u ↔
      traceMap (P.eqs ∪ a) P.rim v = traceMap (P.eqs ∪ a) P.rim u
    rw [hleft, hright]
    exact hforest
  exact (htrace x y).mpr (E.forestFilling_noCrossing hgeo i a ha hxy hyz hzw
    ((htrace x z).mp hxz) ((htrace y w).mp hyw))

theorem composeInsertion_noCrossing {a : ℕ} (E : RimExterior k K (Fin k ⊕ Fin a))
    (hrim : E.outside.rim = Sum.inl) (he : E.outside.eqs = ∅)
    (hgeo : E.ForestAttachmentsCrossFree) (p : Insert j U) (hp : p.fill.NoCrossing) :
    (E.composeInsertion p).fill.NoCrossing := by
  rw [E.composeInsertion_fill p hrim]
  exact (E.compose p).noCrossing_relabel _ (E.compose_noCrossing he hgeo p hp)

end RimExterior
end FiveMinus
