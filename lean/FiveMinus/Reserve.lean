module

public import FiveMinus.Partitions
public import FiveMinus.Boundary
public import FiveMinus.Theorem
public import FiveMinus.BasicSolution

@[expose] public section

/-! A bounded patch is sufficient once it admits *any* positive reserve.
There is no bound in the hypotheses on the number of tests or their weights. -/
noncomputable section
namespace FiveMinus
open Finset
open scoped Classical
universe u

variable {V : Type u} [Fintype V] {l r : ℕ}

/-- Gluing data for a finite family of formal tests. -/
structure Patch (G : SimpleGraph V) (l r : ℕ) where
  W : Type u
  [fin : Fintype W]
  exterior : SimpleGraph W
  planar : exterior.IsPlanar
  smaller : Fintype.card W < Fintype.card V
  D : Type
  [coords : Fintype D]
  perimeter : ℕ
  labels : D ↪ NoncrossingPartition perimeter
  dimension : 4 ^ perimeter ≤ r
  I : Type
  [finiteTests : Fintype I]
  eval : Exterior.{u} D (Fintype.card V) (chrom exterior)
  patch : Word D l
  glue : ∀ x, (patch.glued eval).value x x = chrom G x
  tests : I → Word D l
  reduce : ∀ i, SumBelow.{u} (Fintype.card V) (fun x => ((tests i).glued eval).value x x)
  k : I
  empty : ∀ x, eval.eval x (tests k).vector = chrom exterior x
  colour : (D → ℝ) →ₗ[ℝ] ℝ
  nonneg : ∀ i, 0 ≤ colour (tests i).vector
  norm : colour (tests k).vector = 1

attribute [instance] Patch.fin Patch.coords Patch.finiteTests

namespace Patch
variable {G : SimpleGraph V} (p : Patch G l r)

theorem rank : Fintype.card p.D ≤ r :=
  (Fintype.card_le_of_embedding p.labels).trans
    ((NoncrossingPartition.card_le p.perimeter).trans p.dimension)

def reserve : Prop :=
  ∃ w : p.I → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < w p.k ∧
    (∑ i, w i • (p.tests i).vector) = p.patch.vector

theorem reduction (h : p.reserve) : Nonempty (Reduction G l r (detBound l r)) := by
  obtain ⟨w, hw, hk, eq⟩ := h
  have hφ : 0 < p.colour (p.tests p.k).vector := by rw [p.norm]; norm_num
  obtain ⟨s, a, hks, hsz, ha, hr, hs⟩ :=
    exists_bounded_solution p.rank (mass_ge l) (fun i => (p.tests i).column)
      p.patch.column (fun i => (p.tests i).column_le) p.patch.column_le
      p.colour p.k w hw hk p.nonneg hφ eq
  change (∑ i ∈ s, a i • (p.tests i).vector) = p.patch.vector at hs
  let t := s.erase p.k
  refine ⟨{ W := p.W
            fin := p.fin
            exterior := p.exterior
            planar := p.planar
            smaller := p.smaller
            patch := p.patch.glued p.eval
            glue := p.glue
            I := ↥t
            finiteTests := inferInstance
            size := by rw [Fintype.card_coe]; exact (card_le_card (erase_subset _ _)).trans hsz
            tests := fun i => (p.tests i.val).glued p.eval
            reduce := fun i => p.reduce i.val
            weights := fun i => a i.val
            bounded := fun i => ha i.val (mem_of_mem_erase i.property)
            empty := a p.k
            reserve := hr
            identity := ?_ }⟩
  intro x
  rw [Word.value_five, ← hs, ← add_sum_erase _ _ hks, map_add, map_smul,
    smul_eq_mul, p.empty, map_sum]
  congr 1
  rw [← t.sum_attach, attach_eq_univ]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, Word.value_five]

end Patch
end FiveMinus
