module

public import FiveMinus.Exposed
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Concatenate two book drawings after reflecting the second. Matching
boundary positions are linked by nested arcs on the exposed side. -/
noncomputable section
namespace FiveMinus.Book
open SimpleGraph
open scoped Classical
variable {D E : Type*} {k : ℕ} {G : SimpleGraph D} {H : SimpleGraph E}

namespace Layout
variable (L : Layout G) (R : Layout H) (s : Fin k → D) (t : Fin k → E)

def joined (G : SimpleGraph D) (H : SimpleGraph E) (s : Fin k → D) (t : Fin k → E) :
    SimpleGraph (D ⊕ E) where
  Adj a b := match a, b with
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | .inl x, .inr y => ∃ i, s i = x ∧ t i = y
    | .inr y, .inl x => ∃ i, s i = x ∧ t i = y
  symm := ⟨by
    rintro (a|a) (b|b) e
    · exact (show G.Adj _ _ from e).symm
    · exact e
    · exact e
    · exact (show H.Adj _ _ from e).symm⟩
  loopless := ⟨by
    rintro (a|a)
    · exact G.irrefl
    · exact H.irrefl⟩

def pos : D ⊕ E → ℝ
  | .inl x => -Real.exp (-L.coord x)
  | .inr x => Real.exp (-R.coord x)

theorem left_lt (a b : D) :
    L.pos R (.inl a) < L.pos R (.inl b) ↔ L.coord a < L.coord b := by
  simp [pos]

theorem right_lt (a b : E) :
    L.pos R (.inr a) < L.pos R (.inr b) ↔ R.coord b < R.coord a := by
  simp [pos]

theorem across (a : D) (b : E) : L.pos R (.inl a) < L.pos R (.inr b) :=
  lt_trans (neg_neg_of_pos (Real.exp_pos _)) (Real.exp_pos _)

def joinedPage : D ⊕ E → D ⊕ E → Bool
  | .inl x, .inl y => L.page x y
  | .inr x, .inr y => R.page x y
  | _, _ => true

def combine (hs : Exposed L s) (ht : Exposed R t) :
    Layout (joined G H s t) where
  coord := ⟨L.pos R, by
    rintro (a|a) (b|b) e
    · simpa [pos, Real.exp_eq_exp, L.coord.injective.eq_iff] using e
    · exact ((L.across R a b).ne e).elim
    · exact ((L.across R b a).ne e.symm).elim
    · simpa [pos, Real.exp_eq_exp, R.coord.injective.eq_iff] using e⟩
  page := L.joinedPage R
  symm := by
    rintro (a|a) (b|b)
    · exact L.symm a b
    · rfl
    · rfl
    · exact R.symm a b
  uncrossed := by
    intro a c b d ac bd eq ab bc cd
    change L.pos R a < L.pos R b at ab
    change L.pos R b < L.pos R c at bc
    change L.pos R c < L.pos R d at cd
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | exact (L.across R _ _).not_gt ab
            | exact (L.across R _ _).not_gt bc
            | exact (L.across R _ _).not_gt cd
            | skip
    · exact L.uncrossed ac bd eq ((L.left_lt R _ _).mp ab)
        ((L.left_lt R _ _).mp bc) ((L.left_lt R _ _).mp cd)
    · obtain ⟨i,rfl,rfl⟩ := bd
      exact hs.clear ac eq i ((L.left_lt R _ _).mp ab) ((L.left_lt R _ _).mp bc)
    · obtain ⟨i,rfl,rfl⟩ := ac
      obtain ⟨j,rfl,rfl⟩ := bd
      have ij : i < j := hs.increasing.lt_iff_lt.mp ((L.left_lt R _ _).mp ab)
      exact (ht.increasing ij).not_gt ((L.right_lt R _ _).mp cd)
    · obtain ⟨i,rfl,rfl⟩ := ac
      exact ht.clear (SimpleGraph.Adj.symm bd) ((R.symm _ _).trans eq.symm) i
        ((L.right_lt R _ _).mp cd) ((L.right_lt R _ _).mp bc)
    · exact R.uncrossed (SimpleGraph.Adj.symm bd) (SimpleGraph.Adj.symm ac)
        ((R.symm _ _).trans (eq.symm.trans (R.symm _ _)))
        ((L.right_lt R _ _).mp cd) ((L.right_lt R _ _).mp bc) ((L.right_lt R _ _).mp ab)
end Layout
end FiveMinus.Book
