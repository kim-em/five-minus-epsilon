module

public import FiveMinus.Join
public import FiveMinus.Global

@[expose] public section

/-! Add the indicators and their complements directly as constant words. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {k l n : ℕ} {H : SimpleGraph (Fin k)} {W : Type u} [Fintype W]

def discrete (H : SimpleGraph (Fin k)) : RimIndex H :=
  ⟨⟨Setoid.ker id, fun _ _ _ _ hab hbc _ hac _ =>
    ((hab.trans hbc).ne hac).elim⟩, fun _ _ h => h.ne⟩

@[simp] theorem discrete_agrees {Q : Type*} (c : Fin k → Q) :
    (discrete H).agrees c := fun _ _ h => congrArg c h

theorem read_discrete {Q : Type*} (c : Fin k → Q) :
    readRim H c (Pi.single (discrete H) 1) = 1 := by
  rw [readRim_single, ite_eq_left (discrete_agrees c)]

theorem Outside.Forests.empty {o : Outside H W} (A : o.Forests n) (x : ℝ) :
    A.exterior.eval x (Pi.single (discrete H) 1) = chrom o.G x := by
  change A.lin x _ = _
  rw [A.lin_single]
  refine congrFun ((A.lower _).poly.ext (polynomial_chrom _) ?_) x
  intro q
  rw [A.counts, chrom_nat]
  simp [Nat.card_eq_fintype_card]

namespace Word
variable {D : Type}
def basis (i : D) : Word D l where
  count := 1
  size := Nat.one_le_two_pow
  index _ := i
  negative _ := false
  degree _ := 0
  bound _ := Nat.zero_le _

def diff (hl : 0 < l) (i j : D) : Word D l where
  count := 2
  size := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 3 * l by omega)
  index a := if a = 0 then i else j
  negative a := decide (a ≠ 0)
  degree _ := 0
  bound _ := Nat.zero_le _

theorem basis_vector [DecidableEq D] (i : D) : (basis (l := l) i).vector = Pi.single i 1 := by
  rw [vector_eq]
  erw [Fin.sum_univ_one]
  simp [basis, sign]
  congr 1; exact Subsingleton.elim _ _

theorem diff_vector [DecidableEq D] (hl : 0 < l) (i j : D) :
    (diff hl i j).vector = Pi.single i 1 - Pi.single j 1 := by
  rw [vector_eq]
  erw [Fin.sum_univ_two]
  simp [diff, sign, sub_eq_add_neg]
  congr 3 <;> exact Subsingleton.elim _ _

theorem constant_value {E : ℝ → ℝ} (w : Word D l) (e : Exterior.{u} D n E)
    (h : ∀ a, w.degree a = 0) (x : ℝ) :
    (w.glued e).value x x = e.eval x w.vector := by
  rw [← value_five]
  simp [Glued.value, glued, h]
end Word
variable {I : Type} (hl : 0 < l) (tests : I → Word (RimIndex H) l)
abbrev TestIndex (H : SimpleGraph (Fin k)) (I : Type) :=
  RimIndex H ⊕ RimIndex H ⊕ I

def withBasis (hl : 0 < l) (tests : I → Word (RimIndex H) l) :
    TestIndex H I → Word (RimIndex H) l
  | .inl i => .basis i
  | .inr (.inl i) => .diff hl (discrete H) i
  | .inr (.inr i) => tests i

include hl in
theorem withBasis_reduce {o : Outside H W} (A : o.Forests n)
    (h : ∀ i, SumBelow.{u} n (fun x => ((tests i).glued A.exterior).value x x))
    (i : TestIndex H I) :
    SumBelow.{u} n (fun x => ((withBasis hl tests i).glued A.exterior).value x x) := by
  rcases i with i | i | i
  · simp only [withBasis, Word.constant_value (Word.basis i) A.exterior (fun _ => rfl), Word.basis_vector]
    change SumBelow.{u} n (fun x => A.lin x _)
    simp_rw [A.lin_single]
    exact A.lower i
  · simp only [withBasis, Word.constant_value (Word.diff hl (discrete H) i) A.exterior (fun _ => rfl),
      Word.diff_vector, map_sub, A.empty]
    change SumBelow.{u} n (fun x => chrom o.G x - A.lin x _)
    simp_rw [A.lin_single]
    exact A.upper i
  · exact h i

include hl in
theorem withBasis_nonneg {Q : Type*} {c : Fin k → Q}
    (h : ∀ i, 0 ≤ readRim H c (tests i).vector) (i : TestIndex H I) :
    0 ≤ readRim H c (withBasis hl tests i).vector := by
  rcases i with i | i | i
  · rw [withBasis, Word.basis_vector, readRim_single]
    split <;> norm_num
  · rw [withBasis, Word.diff_vector, map_sub, read_discrete, readRim_single]
    split <;> norm_num
  · exact h i

end FiveMinus
