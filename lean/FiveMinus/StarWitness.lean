module

public import FiveMinus.StarRename
public import FiveMinus.Extract

@[expose] public section

/-! A critical patch witness supplies the named-test evaluation and the proper vertex-deletion
positivity used by the degree-five and four-fives arguments. -/

noncomputable section
namespace FiveMinus

open Finset SimpleGraph
open scoped Classical

universe u
variable {k m l n : ℕ} {H : SimpleGraph (Fin k)} {V W : Type u} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {o : Outside H W}

namespace NamedTest

variable {Q : Type*}

/-- A named test is admissible if its vector is that of a smaller planar replacement. -/
def AdmitsReplacement (o : Outside H W) (l n : ℕ) (t : NamedTest (Fin k ⊕ Fin m)) : Prop :=
  ∃ R : Replacement o l n, R.word.vector = t.boundaryVector Sum.inl H

/-- Size, noncrossing equality components, and planarity after gluing suffice for admissibility. -/
theorem admitsReplacement (t : NamedTest (Fin k ⊕ Fin m)) (o : Outside H W)
    (hsize : Fintype.card W + Fintype.card t.Interior < n) (hplan : (o.joined t.numbered).IsPlanar)
    (hnc : (t.filling Sum.inl).NoCrossing) (hfits : (t.filling Sum.inl).Fits l) :
    t.AdmitsReplacement o l n := by
  let R : Replacement o l n := ⟨_, t.numbered, hsize, hplan, t.numbered_noCrossing hnc,
    t.numbered_fits hfits⟩
  refine ⟨R, ?_⟩
  change (t.numbered.fill.word H R.nc R.fits).vector = t.boundaryVector Sum.inl H
  rw [← Filling.projectedVector_eq_word _ _ R.nc R.fits, t.numbered_vector]

/-- Admissibility from a drawing on the live interior names, before their numbering. -/
theorem admitsReplacement_unindexed (t : NamedTest (Fin k ⊕ Fin m)) (o : Outside H W)
    (hsize : Fintype.card W + Fintype.card t.Interior < n) (hplan : (o.joined t.unindexed).IsPlanar)
    (hnc : (t.filling Sum.inl).NoCrossing) (hfits : (t.filling Sum.inl).Fits l) :
    t.AdmitsReplacement o l n :=
  t.admitsReplacement o hsize (t.numbered_planar o hplan) hnc hfits

/-- The retained interior names embed in the original interior. -/
def interiorEmbedding (t : NamedTest (Fin k ⊕ Fin m)) : Fin (Fintype.card t.Interior) ↪ Fin m :=
  (Fintype.equivFin t.Interior).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem numbering_label (t : NamedTest (Fin k ⊕ Fin m)) (x : Fin k ⊕ Fin (Fintype.card t.Interior)) :
    (t.numbering x).val = Sum.map id t.interiorEmbedding x := by cases x <;> rfl

private theorem ofGraph_eqs_empty (A : SimpleGraph (Fin k ⊕ Fin m)) (r : Finset (Fin k ⊕ Fin m)) :
    (NamedTest.ofGraph A r).numbered.eqs = ∅ := by
  ext q
  constructor
  · intro h
    obtain ⟨z, hz, _⟩ := (mem_pairs _ _ _).mp h
    obtain ⟨xy, hxy, _⟩ := mem_image.mp hz
    exact ((mem_filter.mp hxy).2.2.2 : False).elim
  · exact fun h => (notMem_empty _ h).elim

theorem ofGraph_neqs_sub {e : Finset (Sym2 (Fin k ⊕ Fin m))} {r : Finset (Fin k ⊕ Fin m)} :
    let t := NamedTest.ofGraph (components e) r
    pairs (Sum.map id t.interiorEmbedding) t.numbered.neqs ⊆ e := by
  let t := NamedTest.ofGraph (components e) r
  change pairs (Sum.map id t.interiorEmbedding) t.numbered.neqs ⊆ e
  intro S hS
  obtain ⟨R, hR, rfl⟩ := (mem_pairs _ _ _).mp hS
  obtain ⟨Q, hQ, rfl⟩ := (mem_pairs _ _ _).mp hR
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hQ
  have he : (components e).Adj x.val y.val := (mem_filter.mp hxy).2.2.2
  have hlabel (u : t.Alive Sum.inl) : Sum.map id t.interiorEmbedding (t.numbering.symm u) = u.val := by
    rw [← t.numbering_label, Equiv.apply_symm_apply]
  simpa [hlabel] using he.1

/-- A live vertex subset of an ordinary rooted graph determines a numbered induced piece. -/
def inducedPiece (e : Finset (Sym2 (Fin k ⊕ Fin m))) (r : Finset (Fin k ⊕ Fin m)) : Piece e :=
  let t := NamedTest.ofGraph (components e) r
  ⟨_, t.interiorEmbedding, t.numbered.neqs, ofGraph_neqs_sub⟩

theorem inducedPiece_fill (e : Finset (Sym2 (Fin k ⊕ Fin m))) (r : Finset (Fin k ⊕ Fin m)) :
    (inducedPiece e r).fill = (NamedTest.ofGraph (components e) r).numbered.fill := by
  unfold inducedPiece Piece.fill ordinary Insert.fill
  rw [ofGraph_eqs_empty]

/-- Every rim edge remains in the numbered induced piece if both rim names are retained. -/
theorem inducedPiece_rim_adj {e : Finset (Sym2 (Fin k ⊕ Fin m))} {r : Finset (Fin k ⊕ Fin m)}
    {i j : Fin k} (hi : Sum.inl i ∈ r) (hj : Sum.inl j ∈ r)
    (hij : (components e).Adj (.inl i) (.inl j)) :
    (components (inducedPiece e r).edges).Adj (.inl i) (.inl j) := by
  let t := NamedTest.ofGraph (components e) r
  let x : t.Alive Sum.inl := t.numbering (.inl i)
  let y : t.Alive Sum.inl := t.numbering (.inl j)
  have hxy : s(x,y) ∈ (t.filling Sum.inl).neqs :=
    mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hi, hj, hij⟩, rfl⟩
  have hne : i ≠ j := fun h => hij.ne (h ▸ rfl)
  refine ⟨(mem_pairs _ _ _).mpr ⟨s(x,y), hxy, ?_⟩, fun h => hne (Sum.inl.inj h)⟩
  change (s(t.numbering (.inl i), t.numbering (.inl j))).map t.numbering.symm = s(.inl i,.inl j)
  simp

theorem inducedPiece_order_lt {e : Finset (Sym2 (Fin k ⊕ Fin m))} {r : Finset (Fin k ⊕ Fin m)}
    (h : r ⊂ univ) (hrim : univ.image (Sum.inl : Fin k → Fin k ⊕ Fin m) ⊆ r) :
    (inducedPiece e r).order < m := by
  let t := NamedTest.ofGraph (components e) r
  change Fintype.card t.Interior < m
  rw [Fintype.card_coe]
  have hsub : t.interiorNames ⊂ (univ : Finset (Fin m)) := by
    obtain ⟨x, _, hx⟩ := Finset.exists_of_ssubset h
    cases x with
    | inl i => exact (hx (hrim (mem_image_of_mem _ (mem_univ i)))).elim
    | inr i =>
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
        intro he
        have hi : i ∈ t.interiorNames := he.symm ▸ mem_univ i
        exact hx (mem_filter.mp hi).2
  simpa only [card_univ, Fintype.card_fin] using Finset.card_lt_card hsub

private theorem ordinary_satisfies {e : Finset (Sym2 (Fin k ⊕ Fin m))}
    (hdiag : ∀ v, s(v,v) ∉ e) (f : (Fin k ⊕ Fin m) → Q) :
    (NamedTest.ofGraph (components e) univ).Satisfies f ↔ Avoids e f := by
  constructor
  · rintro ⟨hn, he⟩ q hq
    induction q using Sym2.ind with
    | mk x y =>
      have hxy : x ≠ y := by
        intro hxy
        subst y
        exact hdiag x hq
      have ha : (components e).Adj x y := ⟨hq, hxy⟩
      simpa using hn x (mem_univ _) y (mem_univ _) ha
  · intro h
    exact ⟨fun x _ y _ he => by simpa using h _ he.1, fun _ _ _ _ he => he.elim⟩

/-- The ordinary rooted graph and the ordinary insertion have the same boundary vector when
no inequality constraint is a loop. -/
theorem ofGraph_univ_vector {e : Finset (Sym2 (Fin k ⊕ Fin m))} (hdiag : ∀ v, s(v,v) ∉ e) :
    (NamedTest.ofGraph (components e) univ).boundaryVector Sum.inl H =
      (ordinary e).fill.projectedVector H := by
  apply Filling.projectedVector_eq_of_counts
  intro q hq c _
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [filling_count]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro f
  simp only [support, NamedTest.ofGraph, mem_union, mem_univ, true_or,
    not_true_eq_false, false_implies, imp_true_iff, and_true, Filling.Allows, ordinary, Insert.fill,
    Matches, notMem_empty]
  change ((NamedTest.ofGraph (components e) univ).Satisfies f ∧ (∀ i, f (Sum.inl i) = c i)) ↔ _
  rw [ordinary_satisfies hdiag f]
  exact and_comm

end NamedTest

namespace Decomposition

variable (d : Decomposition G o l) {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {hs : d.original = ordinary s}
variable {p : Piece s} (w : d.Witness s hs p)

/-- The evaluation supplied by an extracted patch witness. The witness provides nonnegativity
on every named test represented by a smaller planar replacement. -/
def Witness.starEvaluation : StarEvaluation (Fin k ⊕ Fin p.order) :=
  StarEvaluation.ofBoundary Sum.inl H w.f (NamedTest.AdmitsReplacement o l (Fintype.card V)) (by
    rintro t ⟨R, hR⟩
    rw [← hR]
    exact w.lower R)

include hs in
/-- An actual colouring of the original graph excludes inequality loops in the extracted piece. -/
theorem piece_noDiag (col : G.Coloring (Fin 5)) (p : Piece s) (v : Fin k ⊕ Fin p.order) :
    s(v,v) ∉ p.edges := by
  have h := (d.parts col).2.property
  have h' : (ordinary s).fill.Allows (o.boundary (d.parts col).1) (d.parts col).2.val := by
    rw [← hs]
    exact h
  intro he
  exact (p.allows h').2 _ he (by simp)

/-- A critical witness makes the ordinary rooted graph critical for the induced deletions used
by the local star argument. -/
theorem Witness.rootedCritical (hdiag : ∀ v, s(v,v) ∉ p.edges) :
    (w.starEvaluation d).RootedCritical (components p.edges) univ := by
  constructor
  · exact subset_univ _
  · change w.f ((NamedTest.ofGraph (components p.edges) univ).boundaryVector Sum.inl H) = 0
    rw [NamedTest.ofGraph_univ_vector hdiag]
    change w.f (p.fill.projectedVector H) = 0
    rw [p.fill.projectedVector_eq_word H (p.noCrossing (d.cross s hs)) (p.fits (d.size s hs))]
    exact w.vanishes
  · intro r hr hrim
    let a := NamedTest.inducedPiece p.edges r
    have hao : a.order < p.order := NamedTest.inducedPiece_order_lt hr hrim
    have hretains : ∀ ⦃i j⦄, H.Adj i j → (components a.edges).Adj (.inl i) (.inl j) :=
      fun {i j} e => NamedTest.inducedPiece_rim_adj
        (hrim (mem_image_of_mem _ (mem_univ i))) (hrim (mem_image_of_mem _ (mem_univ j))) (w.rim e)
    have hpositive := w.positive a (Or.inl hao) hretains
    change 0 < w.f ((NamedTest.ofGraph (components p.edges) r).boundaryVector Sum.inl H)
    have hvec : d.target s hs (p.restrict a) =
        (NamedTest.ofGraph (components p.edges) r).boundaryVector Sum.inl H := by
      rw [← NamedTest.numbered_vector]
      unfold target
      rw [← Filling.projectedVector_eq_word]
      exact congrArg (fun f => f.projectedVector H) (NamedTest.inducedPiece_fill p.edges r)
    rwa [← hvec]

/-- The original graph colouring supplies the loop-free hypothesis for the induced-piece
criticality statement. -/
theorem Witness.rootedCritical_of_colouring (col : G.Coloring (Fin 5)) :
    (w.starEvaluation d).RootedCritical (components p.edges) univ :=
  w.rootedCritical d (d.piece_noDiag (hs := hs) col p)

end Decomposition
end FiveMinus
