module

public import FiveMinus.BasisTests

@[expose] public section

/-! From a partition into exterior and interior vertices to a patch. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {k l r n : ℕ} {H : SimpleGraph (Fin k)} {W V : Type u} [Fintype W] [Fintype V]
  {G : SimpleGraph V} {o : Outside H W}

structure Replacement (o : Outside H W) (l n : ℕ) where
  m : ℕ
  p : Insert k (Fin m)
  size : Fintype.card W + m < n
  plan : (o.joined p).IsPlanar
  nc : p.fill.NoCrossing
  fits : p.fill.Fits l

namespace Replacement
variable (t : Replacement o l n)
def word := t.p.fill.word H t.nc t.fits

theorem reduce (closed : ContractionClosed.{u}) (A : o.Forests n) :
    SumBelow.{u} n (fun x => (t.word.glued A.exterior).value x x) :=
  o.reduceInsert t.p closed A t.nc t.fits (by simpa using t.size) t.plan

theorem nonneg {c : Fin k → Fin 5} (hc : Respects H (Setoid.ker c)) :
    0 ≤ readRim H c t.word.vector := t.p.fill.vector_nonneg t.nc t.fits hc
end Replacement

structure Decomposition (G : SimpleGraph V) (o : Outside H W) (l : ℕ) where
  exterior : o.G.IsPlanar
  smaller : Fintype.card W < Fintype.card V
  forests : ∀ i, o.Augmentation i
  m : ℕ
  original : Insert k (Fin m)
  nc : original.fill.NoCrossing
  fits : original.fill.Fits l
  glue : ∀ q : ℕ, o.Coupled original.fill q ≃ G.Coloring (Fin q)

namespace Decomposition
variable (d : Decomposition G o l) (closed : ContractionClosed.{u})
  (hl : 0 < l) (hr : 4 ^ k ≤ r) {I : Type} [Fintype I]
  (t : I → Replacement o l (Fintype.card V))
  (c : G.Coloring (Fin 5))

def parts := (d.glue 5).symm c

def patch (d : Decomposition G o l) (closed : ContractionClosed.{u})
    (hl : 0 < l) (hr : 4 ^ k ≤ r) (t : I → Replacement o l (Fintype.card V))
    (c : G.Coloring (Fin 5)) : Patch G l r where
  W := W
  exterior := o.G
  planar := d.exterior
  smaller := d.smaller
  D := RimIndex H
  perimeter := k
  labels := Function.Embedding.subtype _
  dimension := hr
  I := TestIndex H I
  eval := (o.forestsOf closed d.smaller d.forests).exterior
  patch := d.original.fill.word H d.nc d.fits
  glue := (o.forestsOf closed d.smaller d.forests).chrom_eq _ _ _ G d.glue
  tests := withBasis hl fun i => (t i).word
  reduce := withBasis_reduce hl _ _ (fun i => (t i).reduce closed _)
  k := .inl (discrete H)
  empty x := by
    rw [withBasis, Word.basis_vector]
    exact (o.forestsOf closed d.smaller d.forests).empty x
  colour := readRim H (o.boundary (d.parts c).1)
  nonneg := withBasis_nonneg hl _ (fun i => (t i).nonneg (o.respects _))
  norm := by rw [withBasis, Word.basis_vector, read_discrete]

theorem full : (d.patch closed hl hr t c).Full := by
  let p := d.patch closed hl hr t c
  have ht (i : TestIndex H I) :
      (withBasis hl (fun j => (t j).word) i).vector ∈ p.cone :=
    PointedCone.subset_hull (mem_image_of_mem (fun j => (p.tests j).vector) (mem_univ i))
  constructor
  · intro i
    change RimIndex H at i
    have h := ht (.inl i)
    rw [withBasis, @Word.basis_vector _ _ (fun a b => Classical.propDecidable (a = b))] at h
    exact h
  · intro i
    change RimIndex H at i
    have h := ht (.inr (.inl i))
    rw [withBasis, @Word.diff_vector _ _ (fun a b => Classical.propDecidable (a = b))] at h
    change (withBasis hl (fun j => (t j).word) (.inl (discrete H))).vector - _ ∈ p.cone
    rw [withBasis, @Word.basis_vector _ _ (fun a b => Classical.propDecidable (a = b))]
    exact h
  · exact d.original.fill.vector_positive d.nc d.fits (o.respects (d.parts c).1)
      _ (d.parts c).2.property

end Decomposition
end FiveMinus
