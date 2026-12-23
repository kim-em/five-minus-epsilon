module

public import FiveMinus.ChargesCriticalSplit
public import FiveMinus.InteriorCountsSpokes

@[expose] public section

/-! Complete positions of deep fives admit the geometric splitting
witness used in the discharging calculation. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open FiveMinus.Discharge FiveMinus.Discharge.MapNeighbors Finset
open scoped Classical

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

theorem Critical.deepSplitWitness (crit : P.Critical) (smaller : SmallerDiscs.{u} M.edgeCount)
    (noniso : P.NoIsolated) (noFour : P.NoFourFives) (chordless : P.NoRimChords)
    (w : Fin P.order) (hw : w ∈ P.actualCounts.deepFives) (i : Fin 5)
    (complete : ((P.actualLayout crit.1 noniso crit.simple crit.len).sectors
      (P.actualGraph noFour)).Complete w i) :
    let J := P.actualIdentification crit.1 noniso
    let G := P.actualGraph noFour
    Nonempty (SplitWitness P.actualCounts (J.link G w (i + 4)) (J.link G w i) (J.link G w (i + 1))
      (P.actualCounts.degree (J.link G w (i + 2)) = 5 ∨
        P.actualCounts.degree (J.link G w (i + 3)) = 5)) := by
  let J := P.actualIdentification crit.1 noniso
  let G := P.actualGraph noFour
  let S := P.deepSpokes crit.1 noniso noFour w hw i
  have center : S.center = P.number (.inr w) := P.deepSpokes_center crit.1 noniso noFour w hw i
  have nameA : S.neighbor 0 = P.number (.inr (J.link G w (i + 4))) :=
    P.deepSpokes_neighbor crit.1 noniso noFour w hw i 0
  have nameX : S.neighbor 1 = P.number (.inr (J.link G w i)) := by
    rw [P.deepSpokes_neighbor, show (1 + 4 : Fin 5) = 0 by decide, add_zero]
  have nameB : S.neighbor 2 = P.number (.inr (J.link G w (i + 1))) :=
    P.deepSpokes_neighbor crit.1 noniso noFour w hw i 2
  have nameY : S.neighbor 3 = P.number (.inr (J.link G w (i + 2))) :=
    P.deepSpokes_neighbor crit.1 noniso noFour w hw i 3
  have nameZ : S.neighbor 4 = P.number (.inr (J.link G w (i + 3))) :=
    P.deepSpokes_neighbor crit.1 noniso noFour w hw i 4
  have deg : Fintype.card {d : D // M.tail d = S.center} = 5 := by
    rw [center]
    exact (P.original_spoke_count crit.1 w).trans (mem_deepFives_iff.mp hw).1
  have tri := P.deepSpokes_triangles crit.1 noniso noFour w hw crit.simple crit.len i complete
  apply Critical.splitWitness P crit smaller crit.len chordless S nameA nameX nameB
    (center.symm ▸ P.number_off w) deg (Or.inl (nameY.symm ▸ P.number_off _)) tri.1 tri.2
  rw [nameY, nameZ, P.degree_five_interior_name, P.degree_five_interior_name]

end FiveMinus.PlaneMap.RotationSystem.Disc
