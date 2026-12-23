module

public import FiveMinus.Euler
public import FiveMinus.Subinsert

@[expose] public section

/-! Gluing two ordinary graphs whose vertex sets overlap exactly in the rim. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {k m : ℕ} {V W : Type u} [Fintype V] [Fintype W]
  {H : SimpleGraph (Fin k)} {G : SimpleGraph V} {o : Outside H W}
  {T : SimpleGraph (Fin k ⊕ Fin m)}

theorem avoids_edges {A Q : Type*} [Fintype A] (J : SimpleGraph A) (f : A → Q) :
    Avoids J.edgeFinset f ↔ ∀ ⦃x y⦄, J.Adj x y → f x ≠ f y := by
  constructor
  · intro h x y e
    simpa using h s(x,y) (by simpa)
  · intro h e he
    induction e using Sym2.ind with
    | mk x y => simpa using h (show J.Adj x y by simpa using he)

structure GraphUnion (G : SimpleGraph V) (o : Outside H W) (T : SimpleGraph (Fin k ⊕ Fin m)) where
  e : (W ⊕ Fin m) ≃ V
  outer : ∀ {x y}, o.G.Adj x y → G.Adj (e (.inl x)) (e (.inl y))
  inner : ∀ {x y}, T.Adj x y → G.Adj (e (o.joinMap x)) (e (o.joinMap y))
  cover : ∀ {x y}, G.Adj x y →
    (∃ a b, o.G.Adj a b ∧ e (.inl a) = x ∧ e (.inl b) = y) ∨
    (∃ a b, T.Adj a b ∧ e (o.joinMap a) = x ∧ e (o.joinMap b) = y)

namespace GraphUnion
variable (g : GraphUnion G o T)

def colourEquiv (q : ℕ) : o.Coupled (ordinary T.edgeFinset).fill q ≃ G.Coloring (Fin q) :=
  (o.joinedEquiv _ q).trans {
    toFun := fun h => Coloring.mk (h.val ∘ g.e.symm) fun {x y} he => by
      have hc := (o.join_constraints _ _).mp h.property
      rcases g.cover he with ⟨a,b,ab,rfl,rfl⟩ | ⟨a,b,ab,rfl,rfl⟩
      · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
          (avoids_edges o.G _).mp hc.2 ab
      · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
          (avoids_edges T _).mp hc.1.2 ab
    invFun := fun f => ⟨f ∘ g.e, (o.join_constraints _ _).mpr
      ⟨⟨by simp [ordinary, Matches], (avoids_edges T _).mpr fun _ _ h => f.valid (g.inner h)⟩,
        (avoids_edges o.G _).mpr fun _ _ h => f.valid (g.outer h)⟩⟩
    left_inv := fun h => Subtype.ext (funext fun x => congrArg h.val (g.e.symm_apply_apply x))
    right_inv := fun f => by ext x; exact congrArg Fin.val (congrArg f (g.e.apply_symm_apply x)) }

include g in
theorem size : Fintype.card W + m = Fintype.card V := by
  simpa using Fintype.card_congr g.e


def inVertex (g : GraphUnion G o T) (hb : Function.Injective o.b) :
    (Fin k ⊕ Fin m) ↪ V :=
  (Function.Embedding.sumMap ⟨o.b,hb⟩ (Function.Embedding.refl _)).trans g.e.toEmbedding

def outVertex (g : GraphUnion G o T) : W ↪ V :=
  ⟨fun x => g.e (.inl x), fun _ _ h => Sum.inl.inj (g.e.injective h)⟩

include g in
omit [Fintype V] [Fintype W] in
theorem inPlanar (hp : G.IsPlanar) (hb : Function.Injective o.b) : T.IsPlanar :=
  (hp.comap (g.inVertex hb)).mono fun _ _ e => g.inner e

include g in
omit [Fintype V] [Fintype W] in
theorem outPlanar (hp : G.IsPlanar) : o.G.IsPlanar :=
  (hp.comap g.outVertex).mono fun _ _ e => g.outer e

def decomposition (g : GraphUnion G o T) (hp : G.IsPlanar) (hb : Function.Injective o.b)
    (euler : EulerBound.{0}) (hk : 3 ≤ k) (hm : 0 < m)
    (bounded : k + m ≤ L)
    (nc : (ordinary T.edgeFinset).fill.NoCrossing)
    (aug : ∀ i, o.Augmentation i) : Decomposition G o L where
  exterior := g.outPlanar hp
  smaller := by have := g.size; omega
  forests := aug
  m := m
  original := ordinary T.edgeFinset
  nc := nc
  fits := by
    have hv : Fintype.card (Fin k ⊕ Fin m) = k + m := by simp
    have he := euler T (g.inPlanar hp hb) (by omega)
    constructor
    · rwa [Nat.card_eq_fintype_card, hv]
    · change T.edgeFinset.card ≤ 3 * L
      omega
  glue := g.colourEquiv
end GraphUnion
end FiveMinus
