module

public import FiveMinus.ChargesBoundaryNames
public import FiveMinus.ChargesWitness

@[expose] public section

/-! An identified minimal zero graph carries the same witness after its live
vertices are renumbered and the admissible size bound decreases. -/

noncomputable section
namespace FiveMinus

open Discharge Finset SimpleGraph
open scoped Classical

universe u
variable {k m m' l : ℕ} {H : SimpleGraph (Fin k)}

private theorem components_edges {A : Type*} [Fintype A] (G : SimpleGraph A) :
    components G.edgeFinset = G := by
  rw [components, coe_edgeFinset, fromEdgeSet_edgeSet]

private theorem component_edges_sub {A : Type*} [Fintype A] (s : Finset (Sym2 A)) :
    (components s).edgeFinset ⊆ s := by
  intro e he
  induction e using Sym2.ind with
  | mk x y => exact (mem_edgeFinset.mp he).1

private def embeddedGraph {A B : Type*} [Fintype A] (G : SimpleGraph A) (f : A ↪ B) :
    SupportedGraph B where
  live := univ.map f
  graph := G.map f
  supported := by
    rintro _ _ ⟨_, x, _, _, rfl, _⟩
    exact mem_map.mpr ⟨x, mem_univ _, rfl⟩

private theorem embedded_vector (s : Finset (Sym2 (Fin k ⊕ Fin m)))
    (f : (Fin k ⊕ Fin m) ↪ (Fin k ⊕ Fin m')) (hf : ∀ i, f (.inl i) = .inl i)
    (hdiag : ∀ x, s(x,x) ∉ s) :
    (embeddedGraph (components s) f).test.boundaryVector Sum.inl H =
      (ordinary s).fill.projectedVector H := by
  have hv := NamedTest.boundaryVector_comap ((components s).map f) f univ Sum.inl H
  have hm : (fun x y : Fin k ⊕ Fin m => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin k ⊕ Fin m)) := Subsingleton.elim _ _
  have hm' : (fun x y : Fin k ⊕ Fin m' => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin k ⊕ Fin m')) := Subsingleton.elim _ _
  rw [hm, hm', comap_map_eq, show f ∘ Sum.inl = Sum.inl from funext hf] at hv
  change (NamedTest.ofGraph ((components s).map f) (univ.map f)).boundaryVector Sum.inl H = _
  rw [← hv]
  exact NamedTest.ofGraph_univ_vector (H := H) (e := s) hdiag

namespace SupportedPatch

/-- The live boundary vertices and precisely the edges of the prescribed rim graph. -/
def rim (H : SimpleGraph (Fin k)) (m : ℕ) : SupportedGraph (Fin k ⊕ Fin m) where
  live := univ.image Sum.inl
  graph := H.map Sum.inl
  supported := by
    rintro _ _ ⟨_, x, _, _, rfl, _⟩
    exact mem_image_of_mem _ (mem_univ x)

end SupportedPatch

namespace Decomposition.Witness

variable {V V' W : Type u} [Fintype V] [Fintype V'] [Fintype W]
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {o : Outside H W}
variable {d : Decomposition G o l} {s : Finset (Sym2 (Fin k ⊕ Fin d.m))}
variable {hs : d.original = ordinary s} {p : Piece s} (w : d.Witness s hs p)
variable (d' : Decomposition G' o l) {T : SimpleGraph (Fin k ⊕ Fin d'.m)}
variable (hs' : d'.original = ordinary T.edgeFinset)

/-- Keep the same boundary functional on a renumbered minimal zero graph. The size
inequality makes every test of the new decomposition a test of the original one. -/
@[no_expose] def rebase (hsize : Fintype.card V' ≤ Fintype.card V)
    {R Q : SupportedGraph (Fin k ⊕ Fin p.order)}
    (hQ : SupportedGraph.MinimalZero (w.starEvaluation d) R Q)
    (hRlive : R.live = univ.image Sum.inl) (hRgraph : R.graph = H.map Sum.inl)
    (e : T ≃g Q.graph.induce (Q.live : Set (Fin k ⊕ Fin p.order)))
    (hrim : ∀ i, (e (.inl i)).val = .inl i) :
    d'.Witness T.edgeFinset hs' (Piece.whole T.edgeFinset) := by
  let f := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ Q.live))
  have hf (i : Fin k) : f (.inl i) = .inl i := hrim i
  have hadj (x y : Fin k ⊕ Fin d'.m) : Q.graph.Adj (f x) (f y) ↔ T.Adj x y := e.map_adj_iff
  have hlive : (univ : Finset (Fin k ⊕ Fin d'.m)).map f = Q.live := by
    ext x
    constructor
    · intro h
      obtain ⟨a, _, rfl⟩ := mem_map.mp h
      exact (e a).property
    · intro hx
      obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
      exact mem_map.mpr ⟨a, mem_univ _, congrArg Subtype.val ha⟩
  have hgraph : T.map f = Q.graph := by
    ext x y
    constructor
    · rintro ⟨_, a, b, hab, rfl, rfl⟩
      exact (hadj a b).mpr hab
    · intro hxy
      obtain ⟨a, ha⟩ := e.surjective ⟨x, Q.supported hxy⟩
      obtain ⟨b, hb⟩ := e.surjective ⟨y, Q.supported hxy.symm⟩
      have hax : f a = x := congrArg Subtype.val ha
      have hby : f b = y := congrArg Subtype.val hb
      exact ⟨hxy.ne, a, b, (hadj a b).mp (by rwa [hax, hby]), hax, hby⟩
  have hwhole : embeddedGraph (components T.edgeFinset) f = Q := by
    cases Q
    simpa only [components_edges, embeddedGraph, SupportedGraph.mk.injEq] using And.intro hlive hgraph
  have hdiag (x : Fin k ⊕ Fin d'.m) : s(x,x) ∉ T.edgeFinset :=
    fun h => T.not_isDiag_of_mem_edgeFinset h (Sym2.mk_isDiag_iff.mpr rfl)
  refine ⟨w.f, w.unit, ?_, w.basis, w.upper, ?_, ?_, ?_⟩
  · intro A
    exact w.lower ⟨A.m, A.p, A.size.trans_le hsize, A.plan, A.nc, A.fits⟩
  · have hz := hQ.zero
    change w.f (Q.test.boundaryVector Sum.inl H) = 0 at hz
    rw [← hwhole, embedded_vector T.edgeFinset f hf hdiag] at hz
    unfold target
    rw [← Filling.projectedVector_eq_word]
    exact hz
  · intro i j hij
    have hR : R.graph.Adj (.inl i) (.inl j) := by
      rw [hRgraph]
      exact ⟨Sum.inl_injective.ne hij.ne, i, j, hij, rfl, rfl⟩
    change (components T.edgeFinset).Adj (.inl i) (.inl j)
    rw [components_edges]
    apply (hadj _ _).mp
    rw [hf, hf]
    exact hQ.rimBelow.2 hR
  · intro a ha haRim
    let g := a.emb.trans f
    let A := embeddedGraph (components a.edges) g
    have hg (i : Fin k) : g (.inl i) = .inl i := hf i
    have hAbelow : A.Below Q := by
      constructor
      · intro x hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hx
        exact (e (a.emb y)).property
      · rintro _ _ ⟨_, x, y, hxy, rfl, rfl⟩
        apply (hadj (a.emb x) (a.emb y)).mpr
        exact mem_edgeFinset.mp (a.sub ((mem_pairs _ _ _).mpr ⟨s(x,y), hxy.1, rfl⟩))
    have hAproper : A.Proper Q := by
      refine ⟨hAbelow, ?_⟩
      rcases ha with ho | he
      · left
        intro heq
        have hcard := congrArg Finset.card (heq.trans hlive.symm)
        change (univ.map g).card = (univ.map f).card at hcard
        simp only [card_map, card_univ, Fintype.card_sum, Fintype.card_fin] at hcard
        change a.order < d'.m at ho
        omega
      · right
        intro heq
        have hmap : (components a.edges).map g = T.map f := heq.trans hgraph.symm
        have hcard : ((components a.edges).map g).edgeFinset.card = (T.map f).edgeFinset.card := by
          simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using
            congrArg (fun J : SimpleGraph (Fin k ⊕ Fin p.order) => J.edgeSet.ncard) hmap
        rw [card_edgeFinset_map, card_edgeFinset_map] at hcard
        have hc := card_le_card (component_edges_sub a.edges)
        rw [hcard] at hc
        exact (not_lt_of_ge hc) he
    have hRbelow : R.Below A := by
      constructor
      · intro x hx
        rw [hRlive] at hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact mem_map.mpr ⟨Sum.inl i, mem_univ _, hg i⟩
      · intro x y hxy
        rw [hRgraph] at hxy
        obtain ⟨ne, i, j, hij, rfl, rfl⟩ := hxy
        exact ⟨ne, Sum.inl i, Sum.inl j, haRim hij, hg i, hg j⟩
    have hpos := hQ.positive A hRbelow hAproper
    change 0 < w.f (A.test.boundaryVector Sum.inl H) at hpos
    have hdiag' (x : Fin k ⊕ Fin a.order) : s(x,x) ∉ a.edges := fun he =>
      hdiag (a.emb x) (a.sub ((mem_pairs _ _ _).mpr ⟨_, he, rfl⟩))
    change 0 < w.f ((embeddedGraph (components a.edges) g).test.boundaryVector Sum.inl H) at hpos
    rw [embedded_vector a.edges g hg hdiag'] at hpos
    unfold target
    rw [← Filling.projectedVector_eq_word]
    exact hpos

private theorem minimalZero_rim :
    SupportedGraph.MinimalZero (w.starEvaluation d) (SupportedPatch.rim H p.order)
      (SupportedPatch.ambient p.edges) := by
  let R := SupportedPatch.rim H p.order
  have hRbelow : R.Below (SupportedPatch.ambient p.edges) := by
    refine ⟨subset_univ _, ?_⟩
    rintro _ _ ⟨_, i, j, hij, rfl, rfl⟩
    exact w.rim hij
  let col := Coloring.mk (G := G) (Fintype.equivFin V) fun {_ _} h =>
    (Fintype.equivFin V).injective.ne h.ne
  let fg := (d.glue (Fintype.card V)).symm col
  have hallows : (ordinary s).fill.Allows (o.boundary fg.1) fg.2.val := by
    rw [← hs]
    exact fg.2.property
  have hdiag (x : Fin k ⊕ Fin p.order) : s(x,x) ∉ p.edges :=
    fun h => (p.allows hallows).2 _ h (Sym2.mk_isDiag_iff.mpr rfl)
  refine ⟨hRbelow, (w.rootedCritical d hdiag).zero, ?_⟩
  intro Q hRQ hproper
  have hle : Q.graph ≤ components p.edges := hproper.1.2
  let a := SupportedPatch.piece Q hle
  have hlt : a.order < p.order ∨ a.edges.card < p.edges.card := by
    rcases hproper.2 with h | h
    · exact Or.inl (SupportedPatch.piece_order_lt Q hle
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, h⟩) hRQ.1)
    · exact Or.inr (SupportedPatch.piece_edges_lt Q hle h)
  have hpos := w.positive a hlt fun {i j} hij =>
    SupportedPatch.piece_rimEdge Q hle
      (hRQ.2 (show R.graph.Adj (.inl i) (.inl j) from
        ⟨Sum.inl_injective.ne hij.ne, i, j, hij, rfl, rfl⟩))
  change 0 < w.f (Q.test.boundaryVector Sum.inl H)
  rw [← Q.test.numbered_vector, ← SupportedPatch.piece_fill Q hle]
  change 0 < w.f ((p.restrict a).fill.projectedVector H)
  rw [(p.restrict a).fill.projectedVector_eq_word H
    ((p.restrict a).noCrossing (d.cross s hs)) ((p.restrict a).fits (d.size s hs))]
  exact hpos

/-- Reroot the original witness on its chosen piece, given its new decomposition and
a rim-preserving graph isomorphism. -/
@[no_expose] def reroot (hsize : Fintype.card V' ≤ Fintype.card V)
    (e : T ≃g components p.edges) (hrim : ∀ i, e (.inl i) = .inl i) :
    d'.Witness T.edgeFinset hs' (Piece.whole T.edgeFinset) := by
  let Q := SupportedPatch.ambient p.edges
  let E : T ≃g Q.graph.induce (Q.live : Set (Fin k ⊕ Fin p.order)) :=
    ⟨(e.toEquiv.trans (Equiv.ofBijective (fun x => ⟨x, mem_univ x⟩) (by
      refine ⟨fun x y h => congrArg Subtype.val h, fun ⟨x, _⟩ => ⟨x, rfl⟩⟩))),
      fun {_ _} => e.map_adj_iff⟩
  exact w.rebase d' hs' hsize w.minimalZero_rim rfl rfl E hrim

end Decomposition.Witness
end FiveMinus
