module

public import FiveMinus.ChargesRestoreConnected
public import FiveMinus.PlaneMapRetainedFaces

@[expose] public section

/-! The restored edge skeleton inherits simple faces from deletion
connectivity of the identified graph. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored

open FiveMinus.Discharge SimpleGraph
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (R : M.Restored)

theorem live_support (nonisolated : ∀ x ∈ R.identified.live, ∃ y, R.identified.graph.Adj x y) :
    R.graphModel.graph.support = {x | x ∈ R.graphModel.live} := by
  ext x
  refine ⟨fun ⟨_, h⟩ => R.graphModel.supported h, ?_⟩
  intro hx
  rcases R.model_live_iff.mp hx with h | h | h
  · exact ⟨R.a, h.symm ▸ R.model_center_left⟩
  · exact ⟨R.v, h.symm ▸ R.model_center_left.symm⟩
  · by_cases e : x = R.b
    · exact ⟨R.v, e.symm ▸ R.model_center_right.symm⟩
    · obtain ⟨y, hy⟩ := nonisolated x h
      obtain ⟨u, z, hu, he, _⟩ := SupportedGraph.selectedEdge_exists R.below R.endsNe hy
      have hne : u ≠ R.a := by
        intro h'
        exact e (by simpa [NamedTest.replace, h'] using he.symm)
      have hux : u = x := by simpa [NamedTest.replace, hne] using he
      exact ⟨z, hux ▸ Or.inl hu⟩

omit [Fintype D] in
theorem retained_eq_ofGraph : R.retained = Retained.ofGraph R.graphModel.graph := rfl

/-- The restored map is a facial skeleton of the original sphere. -/
theorem facial (sphere : M.Sphere) (hs : M.SimpleEdges)
    (nonisolated : ∀ x ∈ R.identified.live, ∃ y, R.identified.graph.Adj x y)
    (base : ∀ x ∈ R.identified.live, (deleted R.identified x).Preconnected) :
    R.retained.Facial := by
  rw [R.retained_eq_ofGraph]
  let K := R.graphModel.graph
  have hle := R.graphBelow.2
  rw [R.originalGraph] at hle
  have hav : R.a ≠ R.v := R.leftEdge.ne.symm
  have hbv : R.b ≠ R.v := R.rightEdge.ne.symm
  let a : K.support := ⟨R.a, ⟨R.v, R.model_center_left.symm⟩⟩
  let v : K.support := ⟨R.v, ⟨R.a, R.model_center_left⟩⟩
  let b : K.support := ⟨R.b, ⟨R.v, R.model_center_right.symm⟩⟩
  let f : Fin 3 → K.support := ![a, v, b]
  have hf : Function.Injective f := by
    intro i j h
    have e := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hav e).elim
      | exact (hav e.symm).elim
      | exact (hbv e).elim
      | exact (hbv e.symm).elim
      | exact (R.endsNe e).elim
      | exact (R.endsNe e.symm).elim
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  have hdel (c : K.support) : ((K.induce K.support).induce {w | w ≠ c}).Preconnected := by
    have hm (x : M.Vertex) : x ∈ K.support ↔ x ∈ R.graphModel.live :=
      Set.ext_iff.mp (R.live_support nonisolated) x
    have hl (y : K.support) : y.val ∈ R.graphModel.live := (hm y.val).mp y.property
    let e : deleted R.graphModel c.val ≃g (K.induce K.support).induce {w | w ≠ c} :=
      ⟨⟨fun x => ⟨⟨x.val, (hm x.val).mpr x.property.1⟩,
          fun h => x.property.2 (congrArg Subtype.val h)⟩,
        fun y => ⟨y.val.val, hl y.val, fun h => y.property (Subtype.ext h)⟩,
        fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩, Iff.rfl⟩
    exact e.preconnected_iff.mp (R.deleted_preconnected (hl c) base)
  have hcon : (K.induce K.support).Preconnected := by
    let g : (K.induce K.support).induce {w | w ≠ v} →g K.induce K.support :=
      ⟨Subtype.val, fun {_ _} h => h⟩
    have attach (x : K.support) : (K.induce K.support).Reachable x a := by
      by_cases h : x = v
      · exact h.symm ▸ (show (K.induce K.support).Adj v a from R.model_center_left).reachable
      · exact (hdel v ⟨x, h⟩ ⟨a, fun he => hav (congrArg Subtype.val he)⟩).map g
    exact fun x y => (attach x).trans (attach y).symm
  exact Retained.facial_of_graph K hle sphere hs hcard hcon hdel

end FiveMinus.PlaneMap.RotationSystem.Restored
