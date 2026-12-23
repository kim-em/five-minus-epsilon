module

public import FiveMinus.ChargesRepresentatives
public import FiveMinus.StarWitness

@[expose] public section

/-! The actual boundary functional is positive on all proper supported
subgraphs, including edge deletions with the same live vertex set. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus

open Discharge Finset SimpleGraph
open scoped Classical

variable {k m : ℕ}

namespace SupportedPatch

abbrev V (k m : ℕ) := Fin k ⊕ Fin m

def ambient (e : Finset (Sym2 (V k m))) : SupportedGraph (V k m) where
  live := Finset.univ
  graph := components e
  supported := fun _ => Finset.mem_univ _

variable (Q : SupportedGraph (V k m))

private theorem numbered_edges :
    pairs (Sum.map id Q.test.interiorEmbedding) Q.test.numbered.neqs ⊆ Q.graph.edgeFinset := by
  intro E hE
  obtain ⟨R, hR, rfl⟩ := (mem_pairs _ _ _).mp hE
  obtain ⟨T, hT, rfl⟩ := (mem_pairs _ _ _).mp hR
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hT
  have he : Q.graph.Adj x.val y.val := (Finset.mem_filter.mp hxy).2.2.2
  have hlabel (u : Q.test.Alive Sum.inl) :
      Sum.map id Q.test.interiorEmbedding (Q.test.numbering.symm u) = u.val := by
    rw [← Q.test.numbering_label, Equiv.apply_symm_apply]
  simpa [hlabel] using (Q.graph.mem_edgeFinset.mpr (show s(x.val,y.val) ∈ Q.graph.edgeSet from he))

private theorem numbered_no_eqs : Q.test.numbered.eqs = ∅ := by
  ext p
  constructor
  · intro h
    obtain ⟨e, he, _⟩ := (mem_pairs _ _ _).mp h
    obtain ⟨xy, hxy, _⟩ := Finset.mem_image.mp he
    exact ((Finset.mem_filter.mp hxy).2.2.2 : False).elim
  · exact fun h => (Finset.notMem_empty _ h).elim

def piece {e : Finset (Sym2 (V k m))} (h : Q.graph ≤ components e) : Piece e :=
  ⟨_, Q.test.interiorEmbedding, Q.test.numbered.neqs, by
    intro q hq
    have hg := SimpleGraph.mem_edgeFinset.mp (numbered_edges Q hq)
    induction q using Sym2.ind with
    | mk x y => exact (h hg).1⟩

theorem piece_fill {e : Finset (Sym2 (V k m))} (h : Q.graph ≤ components e) :
    (piece Q h).fill = Q.test.numbered.fill := by
  unfold piece Piece.fill ordinary Insert.fill
  rw [numbered_no_eqs Q]

theorem piece_order_lt {e : Finset (Sym2 (V k m))} (h : Q.graph ≤ components e)
    (hlive : Q.live ⊂ Finset.univ)
    (hrim : Finset.univ.image (Sum.inl : Fin k → V k m) ⊆ Q.live) :
    (piece Q h).order < m := by
  change Fintype.card (NamedTest.ofGraph (components e) Q.live).Interior < m
  exact NamedTest.inducedPiece_order_lt (e := e) hlive hrim

theorem piece_edges_lt {e : Finset (Sym2 (V k m))} (h : Q.graph ≤ components e)
    (hlt : Q.graph ≠ components e) : (piece Q h).edges.card < e.card := by
  have hsub : Q.graph.edgeFinset ⊂ (components e).edgeFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro q hq
      exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono h (SimpleGraph.mem_edgeFinset.mp hq))
    · exact fun he => hlt (SimpleGraph.edgeFinset_inj.mp he)
  have hmapped (Q : SupportedGraph (V k m)) :
      Function.Injective (Sum.map (id : Fin k → Fin k) Q.test.interiorEmbedding) := by
    intro x y he
    cases x <;> cases y <;> simp_all [Q.test.interiorEmbedding.injective.eq_iff]
  have himage : (pairs (Sum.map id Q.test.interiorEmbedding) Q.test.numbered.neqs).card =
      Q.test.numbered.neqs.card := by
    let f : Sym2 (Fin k ⊕ Fin (Fintype.card Q.test.Interior)) → Sym2 (V k m) :=
      Sym2.map (Sum.map id Q.test.interiorEmbedding)
    have heq : pairs (Sum.map id Q.test.interiorEmbedding) Q.test.numbered.neqs =
        Q.test.numbered.neqs.image f := by
      ext p
      simp [pairs, f]
    rw [heq]
    exact Finset.card_image_of_injective _ (Sym2.map.injective (hmapped Q))
  have hc := Finset.card_le_card (numbered_edges Q)
  rw [himage] at hc
  have hlt' := Finset.card_lt_card hsub
  have hm : (components e).edgeFinset ⊆ e := by
    intro p hp
    induction p using Sym2.ind with
    | mk x y => exact (SimpleGraph.mem_edgeFinset.mp hp).1
  exact (hc.trans_lt hlt').trans_le (Finset.card_le_card hm)

theorem piece_rimEdge {e : Finset (Sym2 (V k m))} (h : Q.graph ≤ components e) {i j : Fin k}
    (he : Q.graph.Adj (.inl i) (.inl j)) :
    (components (piece Q h).edges).Adj (.inl i) (.inl j) := by
  let t := Q.test
  have hi : (t.numbering (.inl i)).val ∈ t.live := Q.supported he
  have hj : (t.numbering (.inl j)).val ∈ t.live := Q.supported he.symm
  have hpair : s(t.numbering (.inl i), t.numbering (.inl j)) ∈ (t.filling Sum.inl).neqs :=
    Finset.mem_image.mpr ⟨(t.numbering (.inl i), t.numbering (.inl j)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj, he⟩, rfl⟩
  change s(Sum.inl i, Sum.inl j) ∈ t.numbered.neqs ∧
    (Sum.inl i : Fin k ⊕ Fin (Fintype.card t.Interior)) ≠ Sum.inl j
  refine ⟨(mem_pairs _ _ _).mpr ⟨_, hpair, ?_⟩, ?_⟩
  · simp
  · rintro h'
    exact Q.graph.irrefl (by simpa only [Sum.inl.inj h'] using he)

end SupportedPatch

namespace Decomposition

universe u
variable {V W : Type u} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph (Fin k)} {o : Outside H W} {l : ℕ}
variable (d : Decomposition G o l) {s : Finset (Sym2 (Fin k ⊕ Fin d.m))}
variable {hs : d.original = ordinary s} {p : Piece s} (w : d.Witness s hs p)

theorem Witness.minimalZero (col : G.Coloring (Fin 5))
    (rim : SupportedGraph (Fin k ⊕ Fin p.order))
    (rimLive : rim.live = Finset.univ.image (Sum.inl : Fin k → Fin k ⊕ Fin p.order))
    (rimBelow : rim.Below (SupportedPatch.ambient p.edges))
    (rimEdges : ∀ ⦃i j⦄, H.Adj i j → rim.graph.Adj (.inl i) (.inl j)) :
    @SupportedGraph.MinimalZero _ instDecidableEqSum (w.starEvaluation d) rim (SupportedPatch.ambient p.edges) := by
  refine ⟨rimBelow, (w.rootedCritical_of_colouring d col).zero, ?_⟩
  intro Q hr hproper
  have hgraph : Q.graph ≤ components p.edges := hproper.1.2
  let q := SupportedPatch.piece Q hgraph
  have hlt : q.order < p.order ∨ q.edges.card < p.edges.card := by
    rcases hproper.2 with hl | he
    · exact Or.inl (SupportedPatch.piece_order_lt Q hgraph
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hl⟩) (rimLive ▸ hr.1))
    · exact Or.inr (SupportedPatch.piece_edges_lt Q hgraph he)
  have hpos := w.positive q hlt
    (fun _ _ h => SupportedPatch.piece_rimEdge Q hgraph (hr.2 (rimEdges h)))
  change 0 < w.f (Q.test.boundaryVector Sum.inl H)
  have hvec : d.target s hs (p.restrict q) = Q.test.boundaryVector Sum.inl H := by
    rw [← NamedTest.numbered_vector]
    unfold target
    rw [← Filling.projectedVector_eq_word]
    exact congrArg (fun f => f.projectedVector H) (SupportedPatch.piece_fill Q hgraph)
  rwa [← hvec]

end Decomposition

end FiveMinus
