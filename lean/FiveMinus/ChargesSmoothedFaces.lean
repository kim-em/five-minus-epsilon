module

public import FiveMinus.ChargesRestoreGraph
public import FiveMinus.ChargesRestoreFacial

@[expose] public section

/-! The identified embedding is simple, and its faces are simple cycles
when the graph is connected after each vertex deletion. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored

open FiveMinus.Discharge SimpleGraph
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (R : M.Restored) (hs : M.SimpleEdges)

theorem smoothed_simpleEdges : (R.path hs).map.SimpleEdges := by
  constructor
  · intro d h
    have c := R.core_of_kept hs d
    have h' := ((R.label_tail hs d).symm.trans
      ((congrArg (R.label hs) h).trans (R.label_head hs d)))
    exact c.2.1.ne h'
  · intro d e ht hh
    have h := SupportedGraph.selectedEdge_unique (R.core_of_kept hs d) (R.core_of_kept hs e)
      ((R.label_tail hs d).symm.trans ((congrArg (R.label hs) ht).trans (R.label_tail hs e)))
      ((R.label_head hs d).symm.trans ((congrArg (R.label hs) hh).trans (R.label_head hs e)))
    exact Subtype.ext (Subtype.ext (hs.unique h.1 h.2))

theorem smoothed_deleted (nonisolated : ∀ x ∈ R.identified.live, ∃ y, R.identified.graph.Adj x y)
    (base : ∀ x ∈ R.identified.live, (deleted R.identified x).Preconnected) :
    ∀ c, ((R.path hs).map.underlyingGraph.induce {w | w ≠ c}).Preconnected := by
  intro c
  let e := R.graphIso hs nonisolated
  let p : ((R.path hs).map.underlyingGraph.induce {w | w ≠ c}) ≃g deleted R.identified (e c).val := by
    refine ⟨⟨fun x => ⟨(e x.val).val, (e x.val).property,
      fun h => x.property (e.injective (Subtype.ext h))⟩,
      fun x => ⟨e.symm ⟨x.val, x.property.1⟩, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro h
      exact x.property.2 (congrArg Subtype.val ((e.apply_symm_apply ⟨x.val, x.property.1⟩).symm.trans
        (congrArg e h)))
    · intro x
      exact Subtype.ext (e.symm_apply_apply x.val)
    · intro x
      exact Subtype.ext (congrArg (fun y : {z // z ∈ R.identified.live} => y.val)
        (e.apply_symm_apply ⟨x.val, x.property.1⟩))
    · intro x y
      exact e.map_adj_iff
  exact p.preconnected_iff.mpr (base _ (e c).property)

theorem smoothed_faces (sphere : M.Sphere) (F : R.retained.Facial)
    (nonisolated : ∀ x ∈ R.identified.live, ∃ y, R.identified.graph.Adj x y)
    (base : ∀ x ∈ R.identified.live, (deleted R.identified x).Preconnected) :
    ∀ f, (R.path hs).map.SimpleFace f :=
  (R.path hs).map.simpleFace_of_vertex_deletion ((R.path hs).sphere (F.sphere sphere))
    (R.smoothed_simpleEdges hs) (R.smoothed_deleted hs nonisolated base)

end FiveMinus.PlaneMap.RotationSystem.Restored
