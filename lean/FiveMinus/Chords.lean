module

public import FiveMinus.Forests

@[expose] public section

/-! Consecutive members of noncrossing blocks form a system of
noncrossing chords. Their equalities generate exactly the partition. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
variable {k : ℕ} {H : SimpleGraph (Fin k)}

def Chords (G : SimpleGraph (Fin k)) : Prop :=
  ∀ ⦃a b c d⦄, a < b → b < c → c < d → G.Adj a c → G.Adj b d → False

namespace RimIndex
variable (p : RimIndex H)

def successive (a b : Fin k) :=
  a < b ∧ p.val.val.r a b ∧ ∀ t, a < t → t < b → ¬ p.val.val.r a t

def forest : SimpleGraph (Fin k) where
  Adj a b := p.successive a b ∨ p.successive b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (lt_irrefl _ (h.elim And.left And.left))⟩

theorem forest_rel {a b} (e : p.forest.Adj a b) : p.val.val.r a b :=
  e.elim (fun h => h.2.1) (fun h => p.val.val.symm h.2.1)

theorem chords : Chords p.forest := by
  intro a b c d ab bc cd ac bd
  have r := p.val.property ab bc cd (p.forest_rel ac) (p.forest_rel bd)
  rcases ac with h | h
  · exact h.2.2 b ab bc r
  · exact (ab.trans bc).not_gt h.1

theorem generates {Q : Type*} (f : Fin k → Q)
    (h : ∀ a b, p.forest.Adj a b → f a = f b) : p.agrees f := by
  suffices ∀ n a b, (b : Fin k).val - (a : Fin k).val = n → a < b →
      p.val.val.r a b → f a = f b by
    intro a b r
    rcases lt_trichotomy a b with lt | eq | gt
    · exact this _ a b rfl lt r
    · rw [eq]
    · exact (this _ b a rfl gt (p.val.val.symm r)).symm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b eq ab r
    by_cases s : ∀ t, a < t → t < b → ¬ p.val.val.r a t
    · exact h a b (.inl ⟨ab,r,s⟩)
    push Not at s
    obtain ⟨t,at',tb,ht⟩ := s
    exact (ih (t.val - a.val) (by omega) a t rfl at' ht).trans
      (ih (b.val - t.val) (by omega) t b rfl tb (p.val.val.trans (p.val.val.symm ht) r))

theorem matches_forest {Q : Type*} (f : Fin k → Q) :
    Matches p.forest.edgeFinset f ↔ p.agrees f := by
  constructor
  · intro h
    apply p.generates
    intro a b e
    simpa using h s(a,b) (by simpa)
  · intro h e he
    induction e using Sym2.ind with
    | mk a b => simpa using h a b (p.forest_rel (by simpa using he))
end RimIndex
end FiveMinus
