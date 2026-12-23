module

public import FiveMinus.Start
public import FiveMinus.Main
public import FiveMinus.Triangulation

@[expose] public section

/-! The remaining geometric arguments take place on a triangulated sphere. -/
noncomputable section
namespace FiveMinus
open PlaneMap PlaneMap.RotationSystem
open scoped Classical
universe u

def SphereSeparators : Prop :=
  ∀ {D : Type u} [Fintype D] {M : RotationSystem D} (h : M.Sphere),
    M.SimpleEdges → (∀ f, M.perimeter f = 3) → Regions.SplitAll h

def CriticalRegions : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} (hp : G.IsPlanar)
    (T : SphericalTriangulation G), G.Coloring (Fin 5) →
      ∃ C : CriticalClass, Regions.Realise T.sphere T.simple T.iso hp
        contractionClosed eulerBound T.triangles C

theorem largeDiscs_of_regions (sep : SphereSeparators.{u}) (crit : CriticalRegions.{u}) :
    LargeDiscs.{u} := by
  intro V inst G hm large
  obtain ⟨T⟩ := sphericalTriangulation_of_maximal hm (by
    rw [Nat.card_eq_fintype_card,L_eq] at large
    omega)
  obtain ⟨col⟩ := five_colour contractionClosed eulerBound G hm.1
  obtain ⟨C,hC⟩ := crit hm.1 T col
  exact T.system large hm.1 contractionClosed eulerBound col (sep T.sphere T.simple T.triangles) C hC

theorem uniform_of_regions (sep : SphereSeparators.{u}) (crit : CriticalRegions.{u}) :
    UniformInterval.{u} :=
  uniform_of_largeDiscs (largeDiscs_of_regions sep crit)
end FiveMinus
