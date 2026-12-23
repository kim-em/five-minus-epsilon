module

public import FiveMinus.Assembly

@[expose] public section

/-! Keep the full cone of the original disc when passing to a subgraph.
The resulting witness is nonnegative on every test of smaller order in
each descendant, since all of these were already tests at the root. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {k l n r : ℕ} {H : SimpleGraph (Fin k)} {W V : Type u} [Fintype W] [Fintype V]
  {G : SimpleGraph V} {o : Outside H W}

instance {U : Type} [Finite U] : Finite (Insert k U) :=
  Finite.of_injective (fun t : Insert k U => (t.eqs, t.neqs)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; rfl)

def Replacement.encode (t : Replacement o l n) :
    Σ i : Fin n, Insert k (Fin i.val) :=
  ⟨⟨t.m, (Nat.le_add_left _ _).trans_lt t.size⟩, t.p⟩

instance : Finite (Replacement o l n) :=
  Finite.of_injective Replacement.encode (by
    rintro ⟨a,b,h,_,_,_⟩ ⟨c,d,j,_,_,_⟩ eq
    obtain rfl : a = c := congrArg (fun x => x.fst.val) eq
    obtain rfl : b = d := (Sigma.mk.inj eq).2.eq
    rfl)

namespace Patch
variable (p : Patch G l r)

theorem unitInterior (full : p.Full) :
    (p.tests p.k).vector ∈ interior (p.cone : Set (p.D → ℝ)) :=
  mem_interior_of_indicator_complements
    (PointedCone.subset_hull (mem_image_of_mem _ (mem_univ p.k)))
    full.indicator full.complement

def family (full : p.Full) {I : Type} (rank : I → ℕ) (proper : I → I → Prop)
    (decrease : ∀ {i j}, proper i j → rank i < rank j) (target : I → p.D → ℝ)
    (positive : ∀ i, 0 < p.colour (target i)) : TestFamily p.D (p.tests p.k).vector where
  I := I
  rank := rank
  proper := proper
  decrease := decrease
  target := target
  cone _ := p.cone
  mono _ := le_rfl
  unitInterior _ := p.unitInterior full
  eval := p.colour.toContinuousLinearMap
  evalUnit := p.norm
  evalNonneg _ x hx := by
    refine nonneg_testCone p.colour.toContinuousLinearMap ?_ hx
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact p.nonneg i
  evalPositive := positive
end Patch
end FiveMinus
