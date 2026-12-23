module

public import FiveMinus.TestDraw

@[expose] public section

noncomputable section
namespace FiveMinus.NamedTest
open Finset
universe u
variable {V : Type*} [DecidableEq V] {k : ℕ} {b : Fin k → V}
    {L : StarEvaluation V} {s : Finset V} {a : NamedTest V} {v : V}

theorem Hosted.canRepeat (h : a.Hosted.{u} b) (hv : ∀ i, b i ≠ v) (live : v ∈ a.live)
    (loop : ¬a.apart v v) (sub : a.live ⊆ s)
    (admit : ∀ t : NamedTest V, t.Hosted.{u} b → t.live ⊂ s → L.admissible t) :
    L.CanRepeat a v := by
  intro p hp E U he hu
  have ne : p ≠ v := by
    rintro rfl
    exact loop ((mem_neighbors _ _ _).mp hp).2
  exact admit _ (h.pivot hv live hp ne he hu) (Finset.ssubset_of_ssubset_of_subset (erase_ssubset live) sub)
end FiveMinus.NamedTest
