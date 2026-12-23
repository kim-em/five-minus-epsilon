module

public import FiveMinus.StarGlue

@[expose] public section

/-! Split a boundary test at the first failed equality. Each resulting constraint graph uses
only edges of the original indicator. -/

noncomputable section
namespace FiveMinus

open Finset Polynomial
open scoped Classical

variable {j k : ℕ} {Q W : Type*} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin j)}

namespace Insert

variable (p : Insert j (Fin 0))

def requireEqual (e : Sym2 (Fin j ⊕ Fin 0)) : Insert j (Fin 0) :=
  {p with eqs := insert e p.eqs}

def requireDifferent (e : Sym2 (Fin j ⊕ Fin 0)) : Insert j (Fin 0) :=
  {p with neqs := insert e p.neqs}

/-- Require every equality in the list. -/
def requireEqualities (es : List (Sym2 (Fin j ⊕ Fin 0))) : Insert j (Fin 0) :=
  {p with eqs := es.toFinset ∪ p.eqs}

/-- The tests which impose all earlier equalities and require the next pair to differ. -/
def firstFailedEqualityTests : Insert j (Fin 0) → List (Sym2 (Fin j ⊕ Fin 0)) → List (Insert j (Fin 0))
  | _, [] => []
  | p, e :: es => p.requireDifferent e :: firstFailedEqualityTests (p.requireEqual e) es

private theorem requireEqualities_cons (e : Sym2 (Fin j ⊕ Fin 0)) (es : List (Sym2 (Fin j ⊕ Fin 0))) :
    p.requireEqualities (e :: es) = (p.requireEqual e).requireEqualities es := by
  unfold requireEqualities requireEqual
  congr 1
  ext x
  simp only [List.toFinset_cons, mem_union, mem_insert]
  tauto

/-- Splitting by the first failed equality uses no new edge. -/
theorem firstFailedEqualityTests_edges (es : List (Sym2 (Fin j ⊕ Fin 0)))
    {t : Insert j (Fin 0)} (ht : t ∈ p.firstFailedEqualityTests es) :
    t.eqs ∪ t.neqs ⊆ es.toFinset ∪ (p.eqs ∪ p.neqs) := by
  induction es generalizing p with
  | nil => simp [firstFailedEqualityTests] at ht
  | cons e es ih =>
    simp only [firstFailedEqualityTests, List.mem_cons] at ht
    rcases ht with rfl | ht
    · intro x hx
      simp only [requireDifferent, mem_union, mem_insert, List.toFinset_cons] at hx ⊢
      tauto
    · intro x hx
      have h := ih (p.requireEqual e) ht hx
      simp only [requireEqual, mem_union, mem_insert, List.toFinset_cons] at h ⊢
      tauto

theorem firstFailedEqualityTests_card_neqs (es : List (Sym2 (Fin j ⊕ Fin 0)))
    {t : Insert j (Fin 0)} (ht : t ∈ p.firstFailedEqualityTests es) :
    t.neqs.card ≤ p.neqs.card + 1 := by
  induction es generalizing p with
  | nil => simp [firstFailedEqualityTests] at ht
  | cons e es ih =>
    simp only [firstFailedEqualityTests, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Finset.card_insert_le _ _
    · exact ih (p.requireEqual e) ht

private theorem count_no_interior (c : Fin j → Q) :
    p.fill.count c = if Matches p.eqs (Sum.elim c Fin.elim0) ∧
      Avoids p.neqs (Sum.elim c Fin.elim0) then 1 else 0 := by
  let g : Fin j ⊕ Fin 0 → Q := Sum.elim c Fin.elim0
  have hg (f : Fin j ⊕ Fin 0 → Q) (hf : p.fill.Allows c f) : f = g := by
    funext x
    cases x with
    | inl i => exact hf.1.1 i
    | inr i => exact i.elim0
  by_cases h : Matches p.eqs g ∧ Avoids p.neqs g
  · let _ : Unique {f : Fin j ⊕ Fin 0 → Q // p.fill.Allows c f} :=
      ⟨⟨g, ⟨⟨fun _ => rfl, h.1⟩, h.2⟩⟩, fun f => Subtype.ext (hg f.val f.property)⟩
    exact Nat.card_unique.trans (ite_eq_left h).symm
  · let _ : IsEmpty {f : Fin j ⊕ Fin 0 → Q // p.fill.Allows c f} :=
      ⟨fun f => h (hg f.val f.property ▸ ⟨f.property.1.2, f.property.2⟩)⟩
    change p.fill.count c = if Matches p.eqs g ∧ Avoids p.neqs g then 1 else 0
    rw [ite_eq_right h]
    simp [Filling.count]

private theorem count_split (e : Sym2 (Fin j ⊕ Fin 0)) (c : Fin j → Q) :
    p.fill.count c = (p.requireEqual e).fill.count c + (p.requireDifferent e).fill.count c := by
  let g : Fin j ⊕ Fin 0 → Q := Sum.elim c Fin.elim0
  have he : Matches (p.requireEqual e).eqs g ↔ (e.map g).IsDiag ∧ Matches p.eqs g := by
    simp only [requireEqual, Matches, forall_mem_insert]
  have hd : Avoids (p.requireDifferent e).neqs g ↔ ¬(e.map g).IsDiag ∧ Avoids p.neqs g := by
    simp only [requireDifferent, Avoids, forall_mem_insert]
  rw [p.count_no_interior, count_no_interior, count_no_interior]
  change (if Matches p.eqs g ∧ Avoids p.neqs g then 1 else 0) =
    (if Matches (p.requireEqual e).eqs g ∧ Avoids p.neqs g then 1 else 0) +
      (if Matches p.eqs g ∧ Avoids (p.requireDifferent e).neqs g then 1 else 0)
  rw [he, hd]
  by_cases hm : Matches p.eqs g <;> by_cases hn : Avoids p.neqs g <;>
    by_cases hq : (e.map g).IsDiag <;> simp [hm, hn, hq]

end Insert

namespace RimExterior

variable (E : RimExterior k K W) [Finite W] [Finite Q]

private theorem count_compose_split (p : Insert j (Fin 0)) (e : Sym2 (Fin j ⊕ Fin 0))
    (c : Fin k → Q) : (E.compose p).count c = (E.compose (p.requireEqual e)).count c +
      (E.compose (p.requireDifferent e)).count c := by
  simp only [E.count_compose]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun f _ => p.count_split e (f.val ∘ E.inner)

/-- The exact extension count splits into the all-equal term and one term for each first
failed equality. -/
theorem count_firstFailedEquality (p : Insert j (Fin 0)) (es : List (Sym2 (Fin j ⊕ Fin 0)))
    (c : Fin k → Q) : (E.compose p).count c = (E.compose (p.requireEqualities es)).count c +
      ((p.firstFailedEqualityTests es).map (fun t => (E.compose t).count c)).sum := by
  induction es generalizing p with
  | nil => simp [Insert.requireEqualities, Insert.firstFailedEqualityTests]
  | cons e es ih =>
    rw [E.count_compose_split p e, ih (p.requireEqual e), p.requireEqualities_cons]
    simp [Insert.firstFailedEqualityTests, add_comm, add_left_comm]

end RimExterior

local instance : Fintype (Setoid (Fin k)) := allRimPartitions k

private theorem read_add (P R : Setoid (Fin k) → Polynomial ℝ) (c : Fin k → Q) (x : ℝ) :
    readPartitionPolynomial (fun s => P s + R s) c x =
      readPartitionPolynomial P c x + readPartitionPolynomial R c x := by
  unfold readPartitionPolynomial
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun s _ => by by_cases h : s ≤ Setoid.ker c <;> simp [h]

private theorem read_list {I : Type*} (P : I → Setoid (Fin k) → Polynomial ℝ)
    (c : Fin k → Q) (x : ℝ) (ts : List I) :
    readPartitionPolynomial (fun s => (ts.map fun p => P p s).sum) c x =
      (ts.map fun p => readPartitionPolynomial (P p) c x).sum := by
  induction ts with
  | nil => simp [readPartitionPolynomial]
  | cons a ts ih => simp only [List.map_cons, List.sum_cons, read_add, ih]

namespace RimIndex

/-- A complement is the list of tests that stop at the first unsuccessful forest equality. -/
def complementTests (i : RimIndex K) : List (Insert j (Fin 0)) :=
  (RimExterior.emptyInsertion j).firstFailedEqualityTests i.basisInsertion.eqs.toList

theorem complementTests_edges (i : RimIndex K) {p : Insert j (Fin 0)} (hp : p ∈ i.complementTests) :
    p.eqs ∪ p.neqs ⊆ i.basisInsertion.eqs := by
  simpa [RimExterior.emptyInsertion] using
    (RimExterior.emptyInsertion j).firstFailedEqualityTests_edges i.basisInsertion.eqs.toList hp

theorem complementTests_card_neqs (i : RimIndex K) {p : Insert j (Fin 0)}
    (hp : p ∈ i.complementTests) : p.neqs.card ≤ 1 := by
  simpa [RimExterior.emptyInsertion] using
    (RimExterior.emptyInsertion j).firstFailedEqualityTests_card_neqs i.basisInsertion.eqs.toList hp

end RimIndex

namespace RimExterior

variable (E : RimExterior k K W) [Finite W] (H : SimpleGraph (Fin k))

/-- The complement of a glued indicator is the sum of its glued first-failure tests. -/
theorem complement_vector (i : RimIndex K) :
    E.outside.projectedVector H - (E.compose i.basisInsertion).projectedVector H =
      (i.complementTests.map fun t => (E.compose t).projectedVector H).sum := by
  let ts := i.complementTests
  let A := fun s => (E.compose i.basisInsertion).partitionCoeff s +
    (ts.map fun t => (E.compose t).partitionCoeff s).sum
  have hreq : (emptyInsertion j).requireEqualities i.basisInsertion.eqs.toList = i.basisInsertion := by
    unfold Insert.requireEqualities emptyInsertion RimIndex.basisInsertion
    simp only [Finset.toList_toFinset, union_empty]
  have hp (s : RimIndex H) := partitionCoeff_ext_at_five H E.outside.partitionCoeff A (by
    intro q _ c _
    have hrOut : readPartitionPolynomial E.outside.partitionCoeff c (q : ℝ) =
        (E.outside.count c : ℝ) := by
      simpa only [Nat.card_fin] using E.outside.partitionCoeff_count c
    have hr (t : Insert j (Fin 0)) : readPartitionPolynomial (E.compose t).partitionCoeff c (q : ℝ) =
        ((E.compose t).count c : ℝ) := by
      simpa only [Nat.card_fin] using (E.compose t).partitionCoeff_count c
    have hn := E.count_firstFailedEquality (emptyInsertion j) i.basisInsertion.eqs.toList c
    rw [E.count_compose_empty, hreq] at hn
    change E.outside.count c = (E.compose i.basisInsertion).count c +
      (ts.map fun t => (E.compose t).count c).sum at hn
    change readPartitionPolynomial E.outside.partitionCoeff c (q : ℝ) =
      readPartitionPolynomial (fun s => (E.compose i.basisInsertion).partitionCoeff s +
        (ts.map fun t => (E.compose t).partitionCoeff s).sum) c (q : ℝ)
    rw [hrOut, read_add, read_list (fun t => (E.compose t).partitionCoeff), hr]
    simp_rw [hr]
    have hc (L : List (Insert j (Fin 0))) :
        ((L.map fun t => (E.compose t).count c).sum : ℝ) =
          (L.map fun t => ((E.compose t).count c : ℝ)).sum := by
      induction L <;> simp_all
    exact (congrArg (Nat.cast : ℕ → ℝ) hn).trans (by rw [Nat.cast_add, hc])) s
  have hp' : E.outside.projectedVector H = (E.compose i.basisInsertion).projectedVector H +
      (ts.map fun t => (E.compose t).projectedVector H).sum := by
    ext s
    have hv (L : List (Insert j (Fin 0))) :
        ((L.map fun t => (E.compose t).partitionCoeff s.val.val).sum).eval 5 =
          ((L.map fun t => (E.compose t).projectedVector H).sum) s := by
      induction L <;> simp_all [Filling.projectedVector]
    simpa only [A, Filling.projectedVector, eval_add, Pi.add_apply, hv] using hp s
  exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hp')

/-- Admissibility of each first-failure term supplies the complement cone condition. -/
theorem complement_mem (i : RimIndex K) (C : PointedCone ℝ (RimIndex H → ℝ))
    (h : ∀ t ∈ i.complementTests, (E.compose t).projectedVector H ∈ C) :
    E.outside.projectedVector H - (E.compose i.basisInsertion).projectedVector H ∈ C := by
  rw [E.complement_vector H i]
  generalize i.complementTests = ts at h ⊢
  induction ts with
  | nil => exact C.zero_mem
  | cons x xs ih =>
    exact C.add_mem (h x List.mem_cons_self) (ih fun t ht => h t (List.mem_cons.mpr (Or.inr ht)))

end RimExterior
end FiveMinus
