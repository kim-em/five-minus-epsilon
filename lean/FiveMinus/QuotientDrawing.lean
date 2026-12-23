module

public import FiveMinus.Constraints

@[expose] public section

/-! Planarity descends along a surjection with connected fibres. -/
noncomputable section
namespace FiveMinus
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

structure Branches (G : SimpleGraph V) (H : SimpleGraph W) (p : V → W) : Prop where
  onto : Function.Surjective p
  lift : ∀ {a b}, H.Adj a b → ∃ x y, G.Adj x y ∧ p x = a ∧ p y = b
  connected : ∀ (f : V → Prop), (∀ x y, G.Adj x y → p x = p y → f x = f y) →
    ∀ x y, p x = p y → f x = f y

namespace Branches
variable {p : V → W} (S : Branches G H p)
include S

theorem injective (h : ∀ x y, G.Adj x y → p x ≠ p y) : Function.Injective p := by
  intro x y e
  exact (S.connected (fun z => x = z) (fun i j a b => (h i j a b).elim) x y e).mp rfl

theorem planar_of_injective (hp : G.IsPlanar) (h : Function.Injective p) : H.IsPlanar := by
  let e := Equiv.ofBijective p ⟨h, S.onto⟩
  apply (hp.comap e.symm.toEmbedding).mono
  intro a b ab
  obtain ⟨x,y,xy,rfl,rfl⟩ := S.lift ab
  change G.Adj (e.symm (e x)) (e.symm (e y))
  simpa

omit S in
theorem adj_or_eq {x y a b : V} (ne : a ≠ b) (h : G.Adj x y) :
    (G.contract a b).Adj (collapse ne x) (collapse ne y) ∨ collapse ne x = collapse ne y := by
  by_cases e : s(x,y) = s(a,b)
  · right
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ne]
  · left
    simpa only [contractHom_apply] using (G.contractHom ne).map_adj (deleteEdges_adj.mpr ⟨h, e⟩)

theorem step {a b : V} (h : G.Adj a b) (e : p a = p b) :
    Branches (G.contract a b) H (fun z => p z.val) := by
  let π := collapse h.ne
  have hπ (x : V) : p (π x).val = p x := congrFun (comp_collapse h.ne p e) x
  constructor
  · intro v
    obtain ⟨x, rfl⟩ := S.onto v
    exact ⟨π x, hπ x⟩
  · intro i j hij
    obtain ⟨x,y,xy,rfl,rfl⟩ := S.lift hij
    refine ⟨π x, π y, ?_, hπ x, hπ y⟩
    exact (adj_or_eq h.ne xy).resolve_right fun eq =>
      hij.ne ((hπ x).symm.trans ((congrArg (fun z => p z.val) eq).trans (hπ y)))
  · intro f hf x y he
    have h' : f (π x.val) = f (π y.val) := by
      apply S.connected (f ∘ π) _ x.val y.val he
      intro i j ij hval
      rcases adj_or_eq h.ne ij with hh | hh
      · exact hf _ _ hh ((hπ i).trans (hval.trans (hπ j).symm))
      · exact congrArg f hh
    rw [show π x.val = x from collapse_of_ne h.ne x.property,
      show π y.val = y from collapse_of_ne h.ne y.property] at h'
    exact h'

theorem planar [Fintype V] (closed : ContractionClosed.{u}) (hp : G.IsPlanar) : H.IsPlanar := by
  suffices ∀ n : ℕ, ∀ {A : Type u} [Fintype A] (J : SimpleGraph A) (q : A → W),
      Fintype.card A = n → Branches J H q → J.IsPlanar → H.IsPlanar from this _ G p rfl S hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A inst J q hcard b plan
    by_cases h : ∀ x y, J.Adj x y → q x ≠ q y
    · exact b.planar_of_injective plan (b.injective h)
    push Not at h
    obtain ⟨x,y,xy,eq⟩ := h
    have lt : Fintype.card {z // z ≠ y} < n :=
      (Fintype.card_subtype_lt (x := y) (by simp)).trans_eq hcard
    exact ih _ lt (J.contract x y) (fun z => q z.val) rfl (b.step xy eq) (closed J plan xy)
end Branches
end FiveMinus
