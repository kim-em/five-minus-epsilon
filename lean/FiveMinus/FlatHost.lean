module

public import FiveMinus.CriticalInduction
public import FiveMinus.ChargesCoreSectors
public import FiveMinus.RetentionDisc
public import FiveMinus.InteriorCountsShort
public import FiveMinus.FlatSite

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc
open Discharge Discharge.MapNeighbors SimpleGraph Certificate
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

theorem Critical.unmarked_star (crit : P.Critical) (noniso : P.NoIsolated)
    (i : Fin P.order) (unmarked : i ∉ P.actualCounts.marked) :
    Fintype.card {d // M.tail d = P.number (.inr i)} = 6 ∧
    ∀ d, M.tail d = P.number (.inr i) → M.perimeter (M.face d) = 3 := by
  obtain ⟨deg,pin⟩ := flat_counts (C := P.actualCounts) crit.actualMinimum unmarked
  refine ⟨(P.original_spoke_count crit.1 i).trans deg,?_⟩
  intro d hd
  let a : P.core.Dart := ⟨d,P.core_spoke_mem_of_no_pins crit.1 pin hd⟩
  let A := P.actualLayout crit.1 noniso crit.simple crit.len
  have h : (P.actualIdentification crit.1 noniso).vertex (P.core.map.tail a) = i :=
    Sum.inr.inj (P.number.injective ((P.coreIndex_tail a).trans hd))
  have mark : (P.actualIdentification crit.1 noniso).vertex (P.core.map.tail a) ∉
      P.actualCounts.marked := h.symm ▸ unmarked
  have addr : A.address a = .triangle := by
    by_contra bad
    exact mark (A.gap_marked (by
      intro f
      ext i
      change i ∈ Finset.univ.image (P.actualBoundary f) ↔ _
      simp only [Finset.mem_image]
      rfl) a bad)
  have hout : P.core.map.face a ∉ P.core.outer := by
    intro e
    change P.core.map.face a ∈ A.outer at e
    rw [FaceLayout.address,dite_eq_left e] at addr
    cases addr
  exact (P.core_perimeter_of_intact a (P.core.intact_of_not_outer a hout)).symm.trans
    (A.triangle_of_address a addr)
end FiveMinus.PlaneMap.RotationSystem.Disc
