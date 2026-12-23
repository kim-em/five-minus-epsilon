module

public import FiveMinus.Reserve
public import FiveMinus.IntegerDeterminant
public import FiveMinus.IntegerWidth

@[expose] public section

/-! An integer reserve identity for a glued replacement. -/
noncomputable section
namespace FiveMinus

open Finset
open scoped Classical
universe u

/-- Variation with the exterior fixed at the final argument. -/
def Glued.Variation {n l : ℕ} {E : ℝ → ℝ} (p : Glued.{u} n l E) (T : ℝ) : Prop :=
  ∀ x, 0 ≤ x → x ≤ 5 → Below.{u} n x →
    |p.value x 5 - p.value x x| ≤ E x * ((5 - x) * T)

variable {V : Type u} [Fintype V]

structure IntegerReduction (G : SimpleGraph V) (R : ℕ) (M T : ℝ) where
  W : Type u
  [fin : Fintype W]
  exterior : SimpleGraph W
  planar : exterior.IsPlanar
  smaller : Fintype.card W < Fintype.card V
  l : ℕ
  patch : Glued.{u} (Fintype.card V) l (chrom exterior)
  glue : ∀ x, patch.value x x = chrom G x
  patchVariation : patch.Variation T
  I : Type
  [finiteTests : Fintype I]
  size : Fintype.card I + 1 ≤ R
  tests : I → Glued.{u} (Fintype.card V) l (chrom exterior)
  testVariation : ∀ i, (tests i).Variation T
  reduce : ∀ i, SumBelow.{u} (Fintype.card V) (fun x => (tests i).value x x)
  denominator : ℕ
  denominator_le : (denominator : ℝ) ≤ M ^ (R - 1)
  weights : I → ℕ
  weights_le : ∀ i, (weights i : ℝ) ≤ M ^ (R - 1)
  empty : ℕ
  reserve : 0 < empty
  identity : ∀ x, (denominator : ℝ) * patch.value x 5 =
    (empty : ℝ) * chrom exterior x + ∑ i, (weights i : ℝ) * (tests i).value x 5

attribute [instance] IntegerReduction.fin IntegerReduction.finiteTests

theorem IntegerReduction.pos {G : SimpleGraph V} {R : ℕ} {M T x : ℝ}
    (p : IntegerReduction G R M T) (ih : Below.{u} (Fintype.card V) x)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hx : 5 - integerWidth R M T ≤ x) (h5 : x ≤ 5) :
    0 < chrom G x := by
  have hR : 0 < R := by have := p.size; omega
  have hx0 : 0 ≤ x := by linarith [integerWidth_le_one hR hM hT]
  have hs := ih p.exterior p.smaller p.planar
  have ht := integer_transfer p.size hM hT hs hx h5
    (fun i => (p.tests i).value x) (p.patchVariation x hx0 h5 ih)
    (fun i => p.testVariation i x hx0 h5 ih) p.denominator p.empty p.weights
    p.reserve p.denominator_le p.weights_le (p.identity x) (fun i => (p.reduce i).nonneg ih)
  have hmul : 0 < (p.denominator : ℝ) * p.patch.value x x := by linarith
  rw [p.glue x] at hmul
  exact pos_of_mul_pos_right hmul (Nat.cast_nonneg _)

/-- One-norm of the integer column at five. -/
def Word.columnMass {D : Type} [Fintype D] {l : ℕ} (w : Word D l) : ℝ :=
  ∑ j, |(w.column j : ℝ)|

namespace Patch

variable {G : SimpleGraph V} {l r : ℕ} (p : Patch G l r)

theorem integerReduction {R : ℕ} {M T : ℝ} (h : p.reserve)
    (unit : (p.tests p.k).columnMass ≤ 1) (card : Fintype.card p.D ≤ R) (hM : 1 ≤ M)
    (patchMass : p.patch.columnMass ≤ M) (testMass : ∀ i, (p.tests i).columnMass ≤ M)
    (patchVariation : (p.patch.glued p.eval).Variation T)
    (testVariation : ∀ i, ((p.tests i).glued p.eval).Variation T) :
    Nonempty (IntegerReduction G R M T) := by
  obtain ⟨w, hw, hk, eq⟩ := h
  have hφ : 0 < p.colour (p.tests p.k).vector := by rw [p.norm]; norm_num
  obtain ⟨s, q, a, hks, hsz, _, hq, ha, hbounds, hi⟩ :=
    exists_integer_solution card hM (fun i => (p.tests i).column) p.patch.column p.k
      unit testMass patchMass p.colour w hw hk p.nonneg hφ eq
  change (∑ i ∈ s, (a i : ℝ) • (p.tests i).vector) = (q : ℝ) • p.patch.vector at hi
  let t := s.erase p.k
  refine ⟨{ W := p.W
            fin := p.fin
            exterior := p.exterior
            planar := p.planar
            smaller := p.smaller
            l := l
            patch := p.patch.glued p.eval
            glue := p.glue
            patchVariation := patchVariation
            I := ↥t
            finiteTests := inferInstance
            size := by
              rw [Fintype.card_coe]
              exact (card_erase_add_one hks).le.trans hsz
            tests := fun i => (p.tests i.val).glued p.eval
            testVariation := fun i => testVariation i.val
            reduce := fun i => p.reduce i.val
            denominator := q
            denominator_le := hq
            weights := fun i => a i.val
            weights_le := fun i =>
              hbounds i.val (mem_of_mem_erase i.property) (ne_of_mem_erase i.property)
            empty := a p.k
            reserve := ha p.k hks
            identity := ?_ }⟩
  intro x
  rw [Word.value_five, ← smul_eq_mul, ← map_smul, ← hi, ← add_sum_erase _ _ hks,
    map_add, map_smul, smul_eq_mul, p.empty, map_sum]
  congr 1
  rw [← t.sum_attach, attach_eq_univ]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, Word.value_five]

end Patch

end FiveMinus
