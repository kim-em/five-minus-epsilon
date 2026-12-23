module

public import FiveMinus.Forests

@[expose] public section

/-! Replace a disc by a new filling on the same rim. The joined constraint
system has exactly the exterior vertices and the new interior vertices. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {k n l : ℕ} {H : SimpleGraph (Fin k)} {W : Type u} [Fintype W] {U : Type}

structure Insert (k : ℕ) (U : Type) where
  eqs : Finset (Sym2 (Fin k ⊕ U))
  neqs : Finset (Sym2 (Fin k ⊕ U))

def Insert.fill (p : Insert k U) : Filling (Fin k) (Fin k ⊕ U) :=
  ⟨Sum.inl, p.eqs, p.neqs⟩

namespace Outside
variable (o : Outside H W) (p : Insert k U)

def joinMap : Fin k ⊕ U → W ⊕ U := Sum.map o.b id

def joinEq := pairs o.joinMap p.eqs

def joinNe := pairs (Sum.inl : W → W ⊕ U) o.G.edgeFinset ∪ pairs o.joinMap p.neqs

def joined :=
  let : DecidableEq (W ⊕ U) := fun a b => Classical.propDecidable (a = b)
  components (o.joinEq p ∪ o.joinNe p)

theorem join_constraints {Q : Type*} (h : W ⊕ U → Q) :
    Matches (o.joinEq p) h ∧ Avoids (o.joinNe p) h ↔
    (Matches p.eqs (h ∘ o.joinMap) ∧ Avoids p.neqs (h ∘ o.joinMap)) ∧
      Avoids o.G.edgeFinset (h ∘ Sum.inl) := by
  have un (a b : Finset (Sym2 (W ⊕ U))) :
      Avoids (a ∪ b) h ↔ Avoids a h ∧ Avoids b h := by
    simp only [Avoids, mem_union]; grind
  rw [joinEq, joinNe, matches_pairs, un, avoids_pairs, avoids_pairs]
  tauto

def joinedEquiv (q : ℕ) :
    o.Coupled p.fill q ≃ Solutions (o.joinEq p) (o.joinNe p) (Fin q) where
  toFun fg := by
    let h : W ⊕ U → Fin q := Sum.elim fg.1 (fg.2.val ∘ Sum.inr)
    have eq : h ∘ o.joinMap = fg.2.val := by
      funext x
      cases x with
      | inl i => exact (fg.2.property.1.1 i).symm
      | inr i => rfl
    refine ⟨h, (o.join_constraints p h).mpr ?_⟩
    rw [eq]
    refine ⟨⟨fg.2.property.1.2, fg.2.property.2⟩, ?_⟩
    intro e he
    induction e using Sym2.ind with
    | mk a b =>
      have ha : o.G.Adj a b := by simpa using he
      exact (show ¬(s(fg.1 a, fg.1 b)).IsDiag by simpa using fg.1.valid ha)
  invFun h := by
    have hc := (o.join_constraints p h.val).mp h.property
    let f : o.G.Coloring (Fin q) := Coloring.mk (h.val ∘ Sum.inl) fun {a b} he => by
      simpa using hc.2 s(a,b) (by simpa)
    exact ⟨f, h.val ∘ o.joinMap, ⟨fun _ => rfl, hc.1.1⟩, hc.1.2⟩
  left_inv fg := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    funext x
    cases x with
    | inl i => exact (fg.2.property.1.1 i).symm
    | inr i => rfl
  right_inv h := by
    apply Subtype.ext
    funext x
    cases x <;> rfl

theorem reduceInsert [Fintype U] (closed : ContractionClosed.{u})
    (A : o.Forests n) (h : p.fill.NoCrossing) (sz : p.fill.Fits l)
    (size : Fintype.card W + Fintype.card U < n) (hp : (o.joined p).IsPlanar) :
    SumBelow.{u} n (fun x => ((p.fill.word H h sz).glued A.exterior).value x x) := by
  obtain ⟨f, hf, eq⟩ := represented_constraints closed (o.joinEq p) (o.joinNe p)
    (by rw [Fintype.card_sum]; exact size) hp
  have he := A.identify p.fill h sz hf.poly fun q =>
    (congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (o.joinedEquiv p q))).trans (eq q).symm
  rw [he]
  exact hf
end Outside
end FiveMinus
