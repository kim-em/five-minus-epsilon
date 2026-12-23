module

public import FiveMinus.Subinsert

@[expose] public section

/-! The test family used to extract a critical ordinary subgraph. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {k l r m : ℕ} {H : SimpleGraph (Fin k)} {W V : Type u} [Fintype W] [Fintype V]
  {G : SimpleGraph V} {o : Outside H W}

noncomputable instance {n : ℕ} : Fintype (Replacement o l n) := Fintype.ofFinite _

theorem Patch.test_mem_cone (p : Patch G l r) (i : p.I) : (p.tests i).vector ∈ p.cone :=
  PointedCone.subset_hull (mem_image_of_mem _ (mem_univ i))

namespace Decomposition
variable (d : Decomposition G o l) (closed : ContractionClosed.{u}) (hl : 0 < l)
  (hr : 4 ^ k ≤ r) (c : G.Coloring (Fin 5))

def allPatch := d.patch closed hl hr id c

variable (s : Finset (Sym2 (Fin k ⊕ Fin d.m))) (hs : d.original = ordinary s)

include hs in
theorem cross : (ordinary s).fill.NoCrossing := hs ▸ d.nc

include hs in
theorem size : (ordinary s).fill.Fits l := hs ▸ d.fits

def target (p : Piece s) :=
  (p.fill.word H (p.noCrossing (d.cross s hs)) (p.fits (d.size s hs))).vector

include hs in
theorem positive (p : Piece s) :
    0 < readRim H (o.boundary (d.parts c).1) (d.target s hs p) := by
  have h := (d.parts c).2.property
  have h' : (ordinary s).fill.Allows (o.boundary (d.parts c).1) (d.parts c).2.val := by
    rw [← hs]
    exact h
  exact p.fill.vector_positive _ _ (o.respects _) _ (p.allows h')

/-- All subgraphs used in critical extraction must retain the entire cycle. -/
abbrev OnRim (H : SimpleGraph (Fin k)) {m : ℕ} (s : Finset (Sym2 (Fin k ⊕ Fin m))) :=
  {p : Piece s // ∀ ⦃i j⦄, H.Adj i j → (components p.edges).Adj (.inl i) (.inl j)}

def family : TestFamily (RimIndex H) (((d.allPatch closed hl hr c).tests
    (d.allPatch closed hl hr c).k).vector) :=
  (d.allPatch closed hl hr c).family (d.full closed hl hr id c)
    (fun i : OnRim H s => i.val.rank) (fun i j => Piece.Proper i.val j.val)
    (fun h => Piece.decrease h) (fun i => d.target s hs i.val)
    (fun i => d.positive c s hs i.val)

include hs in
theorem root : d.target s hs (Piece.whole s) =
    (d.allPatch closed hl hr c).patch.vector := by
  change _ = (d.original.fill.word H d.nc d.fits).vector
  suffices ∀ (a : Insert k (Fin d.m)) (nc : a.fill.NoCrossing) (sz : a.fill.Fits l),
      a = ordinary s → d.target s hs (Piece.whole s) = (a.fill.word H nc sz).vector from
    this d.original d.nc d.fits hs
  rintro _ _ _ rfl
  rfl

theorem test_mem (t : Replacement o l (Fintype.card V)) :
    t.word.vector ∈ (d.allPatch closed hl hr c).cone := by
  let p := d.allPatch closed hl hr c
  exact p.test_mem_cone (show TestIndex H (Replacement o l (Fintype.card V)) from .inr (.inr t))


structure Witness (p : Piece s) where
  f : StrongDual ℝ (RimIndex H → ℝ)
  unit : f (Pi.single (discrete H) 1) = 1
  lower : ∀ t : Replacement o l (Fintype.card V), 0 ≤ f t.word.vector
  basis : ∀ j, 0 ≤ f (Pi.single j 1)
  upper : ∀ j, f (Pi.single j 1) ≤ 1
  vanishes : f (d.target s hs p) = 0
  rim : ∀ ⦃i j⦄, H.Adj i j → (components p.edges).Adj (.inl i) (.inl j)
  positive : ∀ a : Piece p.edges, a.order < p.order ∨ a.edges.card < p.edges.card →
    (∀ ⦃i j⦄, H.Adj i j → (components a.edges).Adj (.inl i) (.inl j)) →
    0 < f (d.target s hs (p.restrict a))

theorem getWitness (p : OnRim H s) (h : (d.family closed hl hr c s hs).Critical p) :
    Nonempty (d.Witness s hs p.val) := by
  obtain ⟨f, hu, hn, hz, hp⟩ := h
  let P := d.allPatch closed hl hr c
  have hunit : (P.tests P.k).vector = Pi.single (discrete H) 1 :=
    Word.basis_vector (l := l) (discrete H)
  have unit : f (Pi.single (discrete H) 1) = 1 := by rw [← hunit]; exact hu
  have hmem (j : TestIndex H (Replacement o l (Fintype.card V))) :
      0 ≤ f (withBasis hl (fun t : Replacement o l (Fintype.card V) => t.word) j).vector :=
    hn _ (P.test_mem_cone j)
  refine ⟨⟨f, unit, fun t => hn _ (d.test_mem closed hl hr c t), ?_, ?_, hz, p.property,
    fun a ha hrim => hp (show OnRim H s from ⟨p.val.restrict a, hrim⟩)
      (p.val.restrict_proper a ha)⟩⟩
  · intro j
    have h := hmem (.inl j)
    rw [withBasis, Word.basis_vector] at h
    exact h
  · intro j
    have h := hmem (.inr (.inl j))
    rw [withBasis, Word.diff_vector, map_sub, unit] at h
    exact sub_nonneg.mp h
end Decomposition

theorem Decomposition.extraction {D : Type u} {a b z : D → ℕ} {i : D}
    (d : Decomposition G o L) (closed : ContractionClosed.{u}) (hl : 0 < L)
    (hr : 4 ^ k ≤ R) (c : G.Coloring (Fin 5))
    (s : Finset (Sym2 (Fin k ⊕ Fin d.m))) (hs : d.original = ordinary s)
    (rim : ∀ ⦃i j⦄, H.Adj i j → (components s).Adj (.inl i) (.inl j))
    (C : CriticalClass)
    (realise : ∀ p : Piece s, d.Witness s hs p → ∃ sk : Area.Skeleton a b z i,
      C.member (b i) sk.order sk.edges (Area.longFaceCount b sk.face)) :
    Extraction a b z i (d.allPatch closed hl hr c) C := by
  refine Or.inr ⟨d.family closed hl hr c s hs, (show Decomposition.OnRim H s from ⟨Piece.whole s, rim⟩), rfl,
    d.root closed hl hr c s hs, ?_⟩
  intro p hp
  obtain ⟨w⟩ := d.getWitness closed hl hr c s hs p hp
  exact realise p.val w
end FiveMinus
