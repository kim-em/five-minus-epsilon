module

public import FiveMinus.ChargesRestoreMap
public import FiveMinus.ChargesMinor

@[expose] public section

/-! Restoring the identified vertex to a path preserves connectivity after
one vertex deletion, because each end supplies a retained edge. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored

open FiveMinus.Discharge SimpleGraph Equiv Finset
open scoped Classical

private theorem preconnected_of_fibers {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : A → B) (base : H.Preconnected) (fiber : ∀ x y, f x = f y → G.Reachable x y)
    (edge : ∀ {x y}, H.Adj x y → ∃ u v, f u = x ∧ f v = y ∧ G.Adj u v) : G.Preconnected := by
  have lift {x y : B} (p : H.Walk x y) :
      ∀ u v, f u = x → f v = y → G.Reachable u v := by
    induction p with
    | nil => exact fun u v hu hv => fiber u v (hu.trans hv.symm)
    | cons h p ih =>
      intro u v hu hv
      obtain ⟨a, b, ha, hb, hab⟩ := edge h
      exact (fiber u a (hu.trans ha.symm)).trans (hab.reachable.trans (ih b v hb hv))
  intro u v
  exact (base (f u) (f v)).elim (fun p => lift p u v rfl rfl)

variable {D : Type*} [Fintype D] {M : RotationSystem D} (R : M.Restored)

abbrev After (P : SupportedGraph M.Vertex) (c : M.Vertex) := {x // x ∈ P.live ∧ x ≠ c}

abbrev deleted (P : SupportedGraph M.Vertex) (c : M.Vertex) : SimpleGraph (After P c) :=
  P.graph.comap Subtype.val

theorem model_live_iff {x : M.Vertex} :
    x ∈ R.graphModel.live ↔ x = R.v ∨ x = R.a ∨ x ∈ R.identified.live := by
  simp only [graphModel, SupportedGraph.restore, Finset.mem_insert]

omit [Fintype D] in
theorem model_center_left : R.graphModel.graph.Adj R.v R.a := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
omit [Fintype D] in
theorem model_center_right : R.graphModel.graph.Adj R.v R.b := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)

theorem model_live_identified {x : M.Vertex} (h : x ∈ R.identified.live) : x ∈ R.graphModel.live :=
  R.model_live_iff.mpr (Or.inr (Or.inr h))

theorem core_preserved {x y : M.Vertex} (hx : x ≠ R.b) (hy : y ≠ R.b)
    (h : R.identified.graph.Adj x y) : R.graphModel.graph.Adj x y := by
  have hxa : x ≠ R.a := fun e => (SupportedGraph.merge_absent_removed_end R.below)
    (e ▸ R.identified.supported h)
  have hya : y ≠ R.a := fun e => (SupportedGraph.merge_absent_removed_end R.below)
    (e ▸ R.identified.supported h.symm)
  apply Or.inl
  refine ⟨SupportedGraph.retained_edge_of_away R.below hx hy h, ?_,
    fun eq => (hxa eq).elim, fun eq => (hya eq).elim⟩
  simpa only [NamedTest.replace, ite_eq_right hxa, ite_eq_right hya] using h

theorem deleted_far_preconnected {c : M.Vertex} (hca : c ≠ R.a) (hcv : c ≠ R.v)
    (hcb : c ≠ R.b) (base : (deleted R.identified c).Preconnected) :
    (deleted R.graphModel c).Preconnected := by
  let q (z : M.Vertex) := R.original.identifiedName R.a R.v R.b z
  have qa : q R.a = R.b := SupportedGraph.merged_name_at_removed_end
  have qv : q R.v = R.b := SupportedGraph.merged_name_at_center
  have qb : q R.b = R.b := SupportedGraph.merged_name_at_kept_end
  have hasName (z : After R.graphModel c) : q z.val ∈ R.identified.live ∧ q z.val ≠ c := by
    rcases R.model_live_iff.mp z.property.1 with h | h | h
    · rw [h, qv]
      exact ⟨R.liveB, hcb.symm⟩
    · rw [h, qa]
      exact ⟨R.liveB, hcb.symm⟩
    · have za : z.val ≠ R.a := fun e => (SupportedGraph.merge_absent_removed_end R.below) (e ▸ h)
      have zv : z.val ≠ R.v := fun e => (SupportedGraph.merge_absent_center R.below) (e ▸ h)
      have eq : q z.val = z.val := SupportedGraph.merged_name_at_other za zv
      exact eq.symm ▸ ⟨h, z.property.2⟩
  let f (z : After R.graphModel c) : After R.identified c := ⟨q z.val, hasName z⟩
  apply preconnected_of_fibers f base
  · intro x y he
    have hxy := congrArg Subtype.val he
    by_cases h : q x.val = R.b
    · let center : After R.graphModel c :=
        ⟨R.v, R.model_live_iff.mpr (Or.inl rfl), hcv.symm⟩
      have attach (z : After R.graphModel c) (hz : q z.val = R.b) :
          (deleted R.graphModel c).Reachable z center := by
        rcases SupportedGraph.merged_name_fiber hz with he | he | he
        · exact (show (deleted R.graphModel c).Adj z center from
            (show R.graphModel.graph.Adj z.val R.v from he.symm ▸ R.model_center_left.symm)).reachable
        · exact (Subtype.ext he : z = center) ▸ SimpleGraph.Reachable.rfl
        · exact (show (deleted R.graphModel c).Adj z center from
            (show R.graphModel.graph.Adj z.val R.v from he.symm ▸ R.model_center_right.symm)).reachable
      exact (attach x h).trans (attach y (hxy.symm.trans h)).symm
    · have unchanged (z : M.Vertex) (hne : q z ≠ R.b) : q z = z := by
        apply SupportedGraph.merged_name_at_other
        · intro eq
          exact hne (eq.symm ▸ qa)
        · intro eq
          exact hne (eq.symm ▸ qv)
      have hx' := unchanged x.val h
      have hy' := unchanged y.val (fun eq => h (hxy.trans eq))
      have eq : x = y := Subtype.ext (hx'.symm.trans (hxy.trans hy'))
      exact eq ▸ SimpleGraph.Reachable.rfl
  · intro x y hxy
    obtain ⟨u, z, he, hu, hz⟩ := SupportedGraph.selectedEdge_exists R.below R.endsNe hxy
    have hAdj : R.graphModel.graph.Adj u z := Or.inl he
    have cu : u ≠ c := by
      intro hu'
      have hc' : R.original.identifiedName R.a R.v R.b c = c :=
        SupportedGraph.merged_name_at_other hca hcv
      have nu : u ≠ R.v := hu'.trans_ne hcv
      have eu : q u = x.val := by simpa [q, SupportedGraph.identifiedName, nu] using hu
      exact x.property.2 (eu.symm.trans (hu' ▸ hc'))
    have cz : z ≠ c := by
      intro hz'
      have hc' : R.original.identifiedName R.a R.v R.b c = c :=
        SupportedGraph.merged_name_at_other hca hcv
      have nz : z ≠ R.v := hz'.trans_ne hcv
      have ez : q z = y.val := by simpa [q, SupportedGraph.identifiedName, nz] using hz
      exact y.property.2 (ez.symm.trans (hz' ▸ hc'))
    have vu : u ≠ R.v := by
      intro h
      have hv := R.identified.supported he.2.1
      have ne : R.v ≠ R.a := fun h' => R.original.graph.irrefl (h' ▸ R.leftEdge)
      exact (SupportedGraph.merge_absent_center R.below) (by simpa [h, NamedTest.replace, ne] using hv)
    have vz : z ≠ R.v := by
      intro h
      have hv := R.identified.supported he.2.1.symm
      have ne : R.v ≠ R.a := fun h' => R.original.graph.irrefl (h' ▸ R.leftEdge)
      exact (SupportedGraph.merge_absent_center R.below) (by simpa [h, NamedTest.replace, ne] using hv)
    exact ⟨⟨u, R.graphModel.supported hAdj, cu⟩, ⟨z, R.graphModel.supported hAdj.symm, cz⟩,
      Subtype.ext (by simpa [f, q, SupportedGraph.identifiedName, vu] using hu),
      Subtype.ext (by simpa [f, q, SupportedGraph.identifiedName, vz] using hz), hAdj⟩

/-- Deleting a vertex of the restored path leaves every surviving path
vertex attached to the unchanged graph with the merged vertex removed. -/
theorem deleted_near_preconnected {c : M.Vertex} (hc : c = R.v ∨ c = R.a ∨ c = R.b)
    (base : (deleted R.identified R.b).Preconnected) : (deleted R.graphModel c).Preconnected := by
  have absentA := SupportedGraph.merge_absent_removed_end R.below
  have absentV := SupportedGraph.merge_absent_center R.below
  have distinct {z : M.Vertex} (hz : z ∈ R.identified.live) (hb : z ≠ R.b) : z ≠ c := by
    intro e
    rcases hc with hc | hc | hc
    · exact absentV (e.trans hc ▸ hz)
    · exact absentA (e.trans hc ▸ hz)
    · exact hb (e.trans hc)
  let e : deleted R.identified R.b →g deleted R.graphModel c :=
    ⟨fun z => ⟨z.val, R.model_live_identified z.property.1, distinct z.property.1 z.property.2⟩,
      fun {x y} h => R.core_preserved x.property.2 y.property.2 h⟩
  -- The homomorphism maps every vertex outside the merged end.
  obtain ⟨yA, hAy, hA, hnotB⟩ := R.onlyA
  obtain ⟨yB, hBy, hB, _⟩ := R.onlyB
  let y₁ : After R.identified R.b := ⟨yA, R.identified.supported hAy.symm, hAy.ne.symm⟩
  let y₂ : After R.identified R.b := ⟨yB, R.identified.supported hBy.symm, hBy.ne.symm⟩
  have attA (z : After R.graphModel c) (he : z.val = R.a) :
      (deleted R.graphModel c).Reachable z (e y₁) := by
    have hg : R.graphModel.graph.Adj R.a yA := Or.inl (R.selected_onlyA hAy hA hnotB)
    exact (show (deleted R.graphModel c).Adj z (e y₁) from
      (show R.graphModel.graph.Adj z.val yA from he.symm ▸ hg)).reachable
  have attB (z : After R.graphModel c) (he : z.val = R.b) :
      (deleted R.graphModel c).Reachable z (e y₂) := by
    have hg : R.graphModel.graph.Adj R.b yB := Or.inl (R.selected_onlyB hBy hB)
    exact (show (deleted R.graphModel c).Adj z (e y₂) from
      (show R.graphModel.graph.Adj z.val yB from he.symm ▸ hg)).reachable
  have attach (z : After R.graphModel c) : ∃ y : After R.identified R.b,
      (deleted R.graphModel c).Reachable z (e y) := by
    rcases R.model_live_iff.mp z.property.1 with h | h | h
    · by_cases ha : R.a = c
      · let b : After R.graphModel c := ⟨R.b, R.model_live_identified R.liveB, fun hb => R.endsNe (ha.trans hb.symm)⟩
        have link : (deleted R.graphModel c).Adj z b :=
          (show R.graphModel.graph.Adj z.val R.b from h.symm ▸ R.model_center_right)
        exact ⟨y₂, link.reachable.trans (attB b rfl)⟩
      · let a : After R.graphModel c := ⟨R.a, R.model_live_iff.mpr (Or.inr (Or.inl rfl)), ha⟩
        have link : (deleted R.graphModel c).Adj z a :=
          (show R.graphModel.graph.Adj z.val R.a from h.symm ▸ R.model_center_left)
        exact ⟨y₁, link.reachable.trans (attA a rfl)⟩
    · exact ⟨y₁, attA z h⟩
    · by_cases hb : z.val = R.b
      · exact ⟨y₂, attB z hb⟩
      · let x : After R.identified R.b := ⟨z.val, h, hb⟩
        have he : z = e x := Subtype.ext rfl
        exact ⟨x, he ▸ SimpleGraph.Reachable.rfl⟩
  intro u v
  obtain ⟨x, hx⟩ := attach u
  obtain ⟨y, hy⟩ := attach v
  exact hx.trans (((base x y).map e).trans hy.symm)

theorem deleted_preconnected {c : M.Vertex} (hc : c ∈ R.graphModel.live)
    (base : ∀ x ∈ R.identified.live, (deleted R.identified x).Preconnected) :
    (deleted R.graphModel c).Preconnected := by
  by_cases ha : c = R.a
  · exact R.deleted_near_preconnected (Or.inr (Or.inl ha)) (base _ R.liveB)
  by_cases hv : c = R.v
  · exact R.deleted_near_preconnected (Or.inl hv) (base _ R.liveB)
  by_cases hb : c = R.b
  · exact R.deleted_near_preconnected (Or.inr (Or.inr hb)) (base _ R.liveB)
  exact R.deleted_far_preconnected ha hv hb (base c (((R.model_live_iff.mp hc).resolve_left hv).resolve_left ha))

end FiveMinus.PlaneMap.RotationSystem.Restored
