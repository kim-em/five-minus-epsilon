module

public import FiveMinus.StarGlueCritical

@[expose] public section

/-! Recognize the full filling and its strict inner subgraphs by their actual edge sets. -/

noncomputable section
namespace FiveMinus

open Finset SimpleGraph
open scoped Classical

variable {k j a m n : ℕ} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin j)}

private theorem pairs_compose {A B C : Type*} (f : A → B) (g : B → C) (s : Finset (Sym2 A)) :
    pairs g (pairs f s) = pairs (g ∘ f) s := by
  simp [pairs, image_image, Function.comp_def, Sym2.map_map]

private theorem pairs_union {A B : Type*} [DecidableEq (Sym2 A)] [DecidableEq (Sym2 B)]
    (f : A → B) (s t : Finset (Sym2 A)) : pairs f (s ∪ t) = pairs f s ∪ pairs f t := by
  ext x
  simp only [mem_pairs, mem_union]
  constructor
  · rintro ⟨y, hy | hy, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨y, Or.inr hy, rfl⟩

private noncomputable abbrev composedDecEq (k a m : ℕ) : DecidableEq ((Fin k ⊕ Fin a) ⊕ Fin m) :=
  fun x y => @instDecidableEqSum (Fin k ⊕ Fin a) (Fin m)
    (fun _ _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _) x y

/-- Keep the first rim labels and use the given numbering of the two sets of interior names. -/
def gluedLabels (e : Fin a ⊕ Fin m ≃ Fin n) : (Fin k ⊕ Fin a) ⊕ Fin m ≃ Fin k ⊕ Fin n :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr e)

/-- Edge-set presentation of an ordinary subdisc and its annular exterior. The two sides may
share an edge of the inner rim. -/
structure OrdinaryGluing (E : RimExterior k K (Fin k ⊕ Fin a)) (H : SimpleGraph (Fin k))
    (innerEdges : Finset (Sym2 (Fin j ⊕ Fin m))) (outerEdges : Finset (Sym2 (Fin k ⊕ Fin n))) where
  number : Fin a ⊕ Fin m ≃ Fin n
  outsideRim : E.outside.rim = Sum.inl
  outsideEqs : E.outside.eqs = ∅
  retainsOuterRim : ∀ ⦃i j⦄, H.Adj i j → s(Sum.inl i,Sum.inl j) ∈ E.outside.neqs
  innerInjective : Function.Injective E.inner
  edgeEquation : pairs (gluedLabels number) (E.compose (ordinary innerEdges)).neqs = outerEdges
  overlap : ∀ e ∈ innerEdges, e.map E.joinMap ∈ pairs (Sum.inl : (Fin k ⊕ Fin a) → _) E.outside.neqs →
    ∃ i j, K.Adj i j ∧ e = s(Sum.inl i,Sum.inl j)

namespace OrdinaryGluing

variable {E : RimExterior k K (Fin k ⊕ Fin a)}
variable {innerEdges : Finset (Sym2 (Fin j ⊕ Fin m))} {outerEdges : Finset (Sym2 (Fin k ⊕ Fin n))}
variable (C : OrdinaryGluing E H innerEdges outerEdges)

include C in
private theorem relabel_compose_ordinary {q r : ℕ} (v : Fin a ⊕ Fin q ≃ Fin r)
    (e : Finset (Sym2 (Fin j ⊕ Fin q))) :
    (E.compose (ordinary e)).relabel (gluedLabels v) =
      (ordinary (pairs (gluedLabels v) (E.compose (ordinary e)).neqs)).fill := by
  have hrim : gluedLabels v ∘ (E.compose (ordinary e)).rim = Sum.inl := by
    funext i
    change gluedLabels v (Sum.inl (E.outside.rim i)) = Sum.inl i
    rw [C.outsideRim]
    rfl
  have hne : (E.compose (ordinary e)).eqs = ∅ := by
    ext x
    simp [RimExterior.compose, ordinary, C.outsideEqs, mem_pairs]
  have hne' : pairs (gluedLabels v) (E.compose (ordinary e)).eqs = ∅ := by
    ext x
    simp [hne, mem_pairs]
  change (⟨gluedLabels v ∘ (E.compose (ordinary e)).rim,
    pairs (gluedLabels v) (E.compose (ordinary e)).eqs,
    pairs (gluedLabels v) (E.compose (ordinary e)).neqs⟩ : Filling (Fin k) (Fin k ⊕ Fin r)) =
    ⟨Sum.inl, ∅, pairs (gluedLabels v) (E.compose (ordinary e)).neqs⟩
  rw [hrim, hne']

include C in
/-- The full composition is the old target's ordinary insertion, after numbering its names. -/
theorem target_vector :
    (E.compose (ordinary innerEdges)).projectedVector H = (ordinary outerEdges).fill.projectedVector H := by
  rw [← Filling.projectedVector_relabel _ (gluedLabels C.number), C.relabel_compose_ordinary,
    C.edgeEquation]

private theorem compose_ordinary_map (p : Piece innerEdges) :
    pairs (Sum.map id p.inclusion) (E.compose (ordinary p.edges)).neqs =
      pairs Sum.inl E.outside.neqs ∪ pairs E.joinMap (pairs p.emb p.edges) := by
  have hleft : (Sum.map id p.inclusion : (Fin k ⊕ Fin a) ⊕ Fin p.order → _) ∘ Sum.inl = Sum.inl := rfl
  have hright : (Sum.map id p.inclusion : (Fin k ⊕ Fin a) ⊕ Fin p.order → _) ∘ E.joinMap =
      E.joinMap ∘ p.emb := by
    funext x
    cases x <;> rfl
  simp only [RimExterior.compose, ordinary, pairs_union, pairs_compose, hleft, hright]

private theorem compose_ordinary_subset (p : Piece innerEdges) :
    pairs (Sum.map id p.inclusion) (E.compose (ordinary p.edges)).neqs ⊆
      (E.compose (ordinary innerEdges)).neqs := by
  rw [compose_ordinary_map]
  intro x hx
  have h := mem_union.mp hx
  let _ : DecidableEq ((Fin k ⊕ Fin a) ⊕ Fin m) := composedDecEq k a m
  rcases h with h | h
  · exact mem_union_left _ h
  · exact mem_union_right _ (pairs_mono E.joinMap p.sub h)

/-- Number the retained part of the inner filling and the entire annular exterior together. -/
def pieceInclusion (p : Piece innerEdges) : Fin (a + p.order) ↪ Fin n :=
  (finSumFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl _) p.inclusion)).trans C.number.toEmbedding

private theorem piece_labels (p : Piece innerEdges) :
    Sum.map id (C.pieceInclusion p) ∘ gluedLabels finSumFinEquiv =
      gluedLabels C.number ∘ Sum.map (id : Fin k ⊕ Fin a → Fin k ⊕ Fin a) p.inclusion := by
  funext x
  rcases x with (i | i) | i <;> simp [pieceInclusion, gluedLabels]

/-- Keep the annular exterior and replace the inner piece by a subgraph. -/
def liftPiece (p : Piece innerEdges) : Piece outerEdges where
  order := a + p.order
  inclusion := C.pieceInclusion p
  edges := pairs (gluedLabels finSumFinEquiv) (E.compose (ordinary p.edges)).neqs
  sub := by
    rw [pairs_compose, C.piece_labels, ← pairs_compose]
    intro x hx
    exact C.edgeEquation ▸ pairs_mono _ (compose_ordinary_subset p) hx

theorem liftPiece_rim (p : Piece innerEdges) :
    ∀ ⦃i j⦄, H.Adj i j → (components (C.liftPiece p).edges).Adj (Sum.inl i) (Sum.inl j) := by
  intro i j hij
  have he : s(Sum.inl (Sum.inl i), Sum.inl (Sum.inl j)) ∈ (E.compose (ordinary p.edges)).neqs := by
    let _ : DecidableEq ((Fin k ⊕ Fin a) ⊕ Fin p.order) := composedDecEq k a p.order
    exact mem_union_left _ ((mem_pairs _ _ _).mpr ⟨s(Sum.inl i,Sum.inl j), C.retainsOuterRim hij, rfl⟩)
  exact ⟨(mem_pairs _ _ _).mpr ⟨_, he, rfl⟩, fun h => hij.ne (Sum.inl.inj h)⟩

theorem liftPiece_vector (p : Piece innerEdges) :
    (E.compose (ordinary p.edges)).projectedVector H = (C.liftPiece p).fill.projectedVector H := by
  rw [← Filling.projectedVector_relabel _ (gluedLabels finSumFinEquiv), C.relabel_compose_ordinary]
  rfl

include C in
private theorem order_eq : a + m = n := by
  simpa using Fintype.card_congr C.number

/-- Strictness is preserved when a proper inner subgraph retains every edge of its rim. -/
theorem liftPiece_strict (p : Decomposition.OnRim K innerEdges)
    (h : p.val.order < m ∨ p.val.edges.card < innerEdges.card) :
    (C.liftPiece p.val).order < n ∨ (C.liftPiece p.val).edges.card < outerEdges.card := by
  rcases h with hsize | hedges
  · left
    change a + p.val.order < n
    rw [← C.order_eq]
    omega
  right
  have hc : (pairs p.val.emb p.val.edges).card < innerEdges.card := by
    rw [pairs_card]
    exact hedges
  obtain ⟨e, he, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have heNoExterior : e.map E.joinMap ∉ pairs Sum.inl E.outside.neqs := by
    intro h
    obtain ⟨i, j, hij, rfl⟩ := C.overlap _ he h
    exact hmiss ((mem_pairs _ _ _).mpr ⟨s(Sum.inl i,Sum.inl j), (p.property hij).1, rfl⟩)
  have hinj : Function.Injective (E.joinMap (U := Fin m)) :=
    Sum.map_injective.mpr ⟨C.innerInjective, Function.injective_id⟩
  have heNoInner : e.map E.joinMap ∉ pairs E.joinMap (pairs p.val.emb p.val.edges) := by
    intro h
    obtain ⟨r, hr, hre⟩ := (mem_pairs _ _ _).mp h
    exact hmiss ((Sym2.map.injective hinj hre) ▸ hr)
  let f := Function.Embedding.sumMap (Function.Embedding.refl (Fin k ⊕ Fin a)) p.val.inclusion
  let S := (E.compose (ordinary p.val.edges)).neqs
  let T := (E.compose (ordinary innerEdges)).neqs
  have hproper : pairs f S ⊂ T := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨compose_ordinary_subset p.val, ?_⟩
    intro heq
    have hin : e.map E.joinMap ∈ T := by
      let _ : DecidableEq ((Fin k ⊕ Fin a) ⊕ Fin m) := composedDecEq k a m
      exact mem_union_right _ ((mem_pairs _ _ _).mpr ⟨e, he, rfl⟩)
    have hsmall : e.map E.joinMap ∈ pairs f S := heq.symm ▸ hin
    change e.map E.joinMap ∈ pairs (Sum.map id p.val.inclusion) S at hsmall
    rw [show S = (E.compose (ordinary p.val.edges)).neqs from rfl, compose_ordinary_map] at hsmall
    exact (mem_union.mp hsmall).elim heNoExterior heNoInner
  have hlt := Finset.card_lt_card hproper
  have hT : T.card = outerEdges.card := by
    calc
      T.card = (pairs (gluedLabels C.number) T).card :=
        (pairs_card (gluedLabels C.number).toEmbedding T).symm
      _ = outerEdges.card := congrArg Finset.card C.edgeEquation
  rw [pairs_card f, hT] at hlt
  change (pairs (gluedLabels finSumFinEquiv) S).card < outerEdges.card
  have hS : (pairs (gluedLabels (k := k) finSumFinEquiv) S).card = S.card :=
    pairs_card (gluedLabels (k := k) finSumFinEquiv).toEmbedding S
  rw [hS]
  exact hlt

/-- The old numbering of the exterior interior names. -/
def exteriorInclusion : Fin a ↪ Fin n :=
  ⟨fun i => C.number (.inl i), fun _ _ h => Sum.inl.inj (C.number.injective h)⟩

/-- The piece remaining after deleting the open interior of the inner disc. -/
def eraseInterior : Piece outerEdges where
  order := a
  inclusion := C.exteriorInclusion
  edges := E.outside.neqs
  sub := by
    have hm : Sum.map (id : Fin k → Fin k) C.exteriorInclusion = gluedLabels C.number ∘ Sum.inl := by
      funext x
      cases x <;> rfl
    rw [hm, ← pairs_compose]
    have hsub : pairs Sum.inl E.outside.neqs ⊆ (E.compose (ordinary innerEdges)).neqs := by
      let _ : DecidableEq ((Fin k ⊕ Fin a) ⊕ Fin m) := composedDecEq k a m
      exact fun _ hx => mem_union_left _ hx
    intro x hx
    exact C.edgeEquation ▸ pairs_mono _ hsub hx

theorem eraseInterior_rim : ∀ ⦃i j⦄, H.Adj i j →
    (components C.eraseInterior.edges).Adj (Sum.inl i) (Sum.inl j) :=
  fun _ _ e => ⟨C.retainsOuterRim e, fun h => e.ne (Sum.inl.inj h)⟩

theorem eraseInterior_strict (hm : 0 < m) : C.eraseInterior.order < n := by
  change a < n
  rw [← C.order_eq]
  omega

theorem eraseInterior_vector :
    E.outside.projectedVector H = C.eraseInterior.fill.projectedVector H := by
  change E.outside.projectedVector H = (ordinary E.outside.neqs).fill.projectedVector H
  have h : E.outside = (ordinary E.outside.neqs).fill := by
    have hr := C.outsideRim
    have he := C.outsideEqs
    cases hE : E.outside with
    | mk rim eqs neqs =>
      rw [hE] at hr he
      change rim = Sum.inl at hr
      change eqs = ∅ at he
      subst rim
      subst eqs
      rfl
  exact congrArg (fun t => t.projectedVector H) h

end OrdinaryGluing
end FiveMinus
