module

public import FiveMinus.Endpoint
public import FiveMinus.MillerDisc

@[expose] public section

/-! The separator part of the interval argument on all triangulated spheres. -/
namespace FiveMinus
universe u

theorem sphereSeparators : SphereSeparators.{u} := by
  intro D inst M h simple tri d large
  exact Miller.rotationSystem_separatorStep h ⟨simple.noLoop,simple.unique⟩ tri d
    (lt_trans (show 1 < N by decide) large)

theorem uniform_of_criticalRegions (crit : CriticalRegions.{u}) : UniformInterval.{u} :=
  uniform_of_regions sphereSeparators crit
end FiveMinus
