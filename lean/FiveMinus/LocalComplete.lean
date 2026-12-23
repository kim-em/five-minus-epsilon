module

public import FiveMinus.CriticalFour
public import FiveMinus.ChargesDeepWitness
public import FiveMinus.ChargesSingleWitness
public import FiveMinus.InteriorShortFaces
public import FiveMinus.CriticalStart
public import FiveMinus.Descent

@[expose] public section

noncomputable section
namespace FiveMinus
open PlaneMap PlaneMap.RotationSystem Discharge
open scoped Classical
universe u

def FlatExclusion : Prop :=
  ∀ {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc),
    P.Critical → P.NoIsolated → P.NoFourFives → P.ShortCutInduction →
    ∀ W : DoubleWheel P.actualCounts, (∀ v ∈ W.vertices, v ∉ P.actualCounts.marked) → False

theorem localStep_of_flat (flat : FlatExclusion.{u}) {D : Type u} [Fintype D]
    {M : RotationSystem D} (P : M.Disc) : P.LocalStep := by
  intro crit ih hm
  by_contra! small
  have noniso := crit.noniso ih hm small
  have short := Disc.LeftCutInduction.shortCuts P (crit.cuts ih)
  have noFour := P.noFourFives_of_critical crit short crit.len
  have chordless := crit.chordless ih hm small
  apply (not_le_of_gt small)
  apply Discharge.MapNeighbors.MapIncidences.bound
  refine P.mapIncidences crit.1 noniso crit.simple crit.len noFour chordless (by omega)
    crit.actualMinimum ?_
  exact {
    deepSplit := fun w hw i sector =>
      Classical.choice (crit.deepSplitWitness ih noniso noFour chordless w hw i sector)
    singleSplit := fun i hw triangles =>
      Classical.choice (crit.singlePairWitness ih noniso noFour chordless i hw triangles)
    shortFaces := P.shortFaces_of_properCuts crit.1 noniso crit.len short
    flatExclusion := flat P crit noniso noFour short }

theorem uniform_of_flat (flat : FlatExclusion.{u}) : UniformInterval.{u} :=
  uniform_of_criticalRegions (criticalRegions_of_step (localStep_of_flat flat))
end FiveMinus
