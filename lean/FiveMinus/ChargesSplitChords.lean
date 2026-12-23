module

public import FiveMinus.ChargesFillingChords
public import FiveMinus.ChargesRestoreMap

@[expose] public section

/-! Discarded spokes supply the chords of the two enlarged face fillings. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored

open FiveMinus.Discharge FiveMinus.Discharge.MapNeighbors
open Equiv Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (R : M.Restored) (hs : M.SimpleEdges)
variable (L : FiveSpokes M) (center : L.center = R.v)
variable (a : L.neighbor 0 = R.a) (b : L.neighbor 2 = R.b)

include hs center a in
theorem firstSpoke : L.spoke 0 = R.q.val :=
  hs.unique ((L.central 0).trans (center.trans R.tail_q.symm)) (a.trans R.head_q.symm)

include hs center b in
theorem secondFlank : L.spoke 2 = (R.retained.map.rev R.p).val :=
  hs.unique ((L.central 2).trans (center.trans R.tail_rev_p.symm)) (b.trans R.head_rev_p.symm)

include hs center a b in
theorem spoke_discarded {i : Fin 5} (h₀ : i ≠ 0) (h₂ : i ≠ 2) :
    L.spoke i ∉ R.retained.darts := by
  intro h
  let d : R.retained.Dart := ⟨L.spoke i, h⟩
  rcases R.center_outgoing hs (d := d) ((L.central i).trans center) with he | he
  · exact L.spoke_ne h₂ ((congrArg Subtype.val he).trans (R.secondFlank hs L center b).symm)
  · exact L.spoke_ne h₀ ((congrArg Subtype.val he).trans (R.firstSpoke hs L center a).symm)

variable (F : R.retained.Facial) (sphere : M.Sphere)

include hs center a b in
theorem split_owners :
    F.faceOwner sphere (M.face (L.spoke 1)) = R.retained.map.face (R.retained.map.rev R.q) ∧
      F.faceOwner sphere (M.face (L.spoke 3)) = R.retained.map.face R.p ∧
      F.faceOwner sphere (M.face (L.spoke 4)) = R.retained.map.face R.p := by
  have turn₁ : M.rot R.q.val = L.spoke 1 := by
    rw [← R.firstSpoke hs L center a, L.next]
    rfl
  have turn₂ : M.rot (R.retained.map.rev R.p).val = L.spoke 3 := by
    rw [← R.secondFlank hs L center b, L.next]
    rfl
  have h := F.split_face_owners sphere R.q (R.retained.map.rev R.p) turn₁ turn₂
    (L.next 3) (R.spoke_discarded hs L center a b (by decide) (by decide))
  rw [R.retained.map.rev_invol R.p] at h
  exact h

omit [Fintype D] in
theorem distinct_spoke_edges {i j : Fin 5} (h : i ≠ j) :
    M.edge (L.spoke i) ≠ M.edge (L.spoke j) := by
  intro he
  rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp he) with he | he
  · exact L.spoke_ne h he
  · have ht := congrArg M.tail he
    change M.tail (L.spoke i) = L.neighbor j at ht
    exact L.noLoop j (ht.symm.trans (L.central i))

include hs L center a b in
theorem yz_empty_two (empty : (F.filling sphere (R.retained.map.face R.p)).order = 0) :
    2 ≤ (F.filling sphere (R.retained.map.face R.p)).deficiency := by
  have h := R.split_owners hs L center a b F sphere
  exact F.empty_filling_deficiency_ge_two sphere h.2.1 h.2.2
    (R.spoke_discarded hs L center a b (by decide) (by decide))
    (R.spoke_discarded hs L center a b (by decide) (by decide))
    (distinct_spoke_edges L (by decide)) empty

theorem selected_if_no_center (d : R.retained.Dart)
    (ht : M.tail d.val ≠ R.v) (hh : M.head d.val ≠ R.v) :
    SupportedGraph.selectedEdge R.original R.identified R.a R.b (M.tail d.val) (M.head d.val) := by
  have h := d.property
  change R.graphModel.graph.Adj (M.tail d.val) (M.head d.val) at h
  exact h.elim id (fun hw => hw.elim (fun h => (ht h.1).elim) (fun h => (hh h.1).elim))


-- The middle spoke and at least one of its two flank edges are discarded.
include hs L center a b in
theorem x_empty_two (tri₀ : M.perimeter (M.face (L.spoke 1)) = 3)
    (tri₁ : M.perimeter (M.face (L.spoke 2)) = 3)
    (empty : (F.filling sphere (R.retained.map.face (R.retained.map.rev R.q))).order = 0) :
    2 ≤ (F.filling sphere (R.retained.map.face (R.retained.map.rev R.q))).deficiency := by
  let d₀ := M.facePerm (L.spoke 1)
  let d₁ := M.facePerm (L.spoke 2)
  have fstep (i : Fin 5) : M.facePerm (M.rev (L.spoke i)) = L.spoke (i + 1) := by
    change M.rot (M.rev (M.rev (L.spoke i))) = _
    rw [M.rev_invol, L.next]
  have h₀ : M.facePerm d₀ = M.rev (L.spoke 0) :=
    M.facePerm.injective ((FaceCycles.triangle_return M (L.spoke 1) tri₀).trans (fstep 0).symm)
  have h₁ : M.facePerm d₁ = M.rev (L.spoke 1) :=
    M.facePerm.injective ((FaceCycles.triangle_return M (L.spoke 2) tri₁).trans (fstep 1).symm)
  have t₀ : M.tail d₀ = L.neighbor 1 := M.tail_facePerm _
  have t₁ : M.tail d₁ = R.b := (M.tail_facePerm _).trans b
  have e₀ : M.head d₀ = R.a :=
    (M.tail_facePerm _).symm.trans ((congrArg M.tail h₀).trans a)
  have e₁ : M.head d₁ = L.neighbor 1 :=
    (M.tail_facePerm _).symm.trans (congrArg M.tail h₁)
  have xv : L.neighbor 1 ≠ R.v := fun he => L.noLoop 1 (he.trans center.symm)
  have av : R.a ≠ R.v := R.leftEdge.ne.symm
  have bv : R.b ≠ R.v := R.rightEdge.ne.symm
  have missing : d₀ ∉ R.retained.darts ∨ d₁ ∉ R.retained.darts := by
    by_contra! h
    have c₀ := R.selected_if_no_center ⟨d₀, h.1⟩ (t₀ ▸ xv) (e₀ ▸ av)
    have c₁ := R.selected_if_no_center ⟨d₁, h.2⟩ (t₁ ▸ bv) (e₁ ▸ xv)
    change SupportedGraph.selectedEdge R.original R.identified R.a R.b (M.tail d₀) (M.head d₀) at c₀
    change SupportedGraph.selectedEdge R.original R.identified R.a R.b (M.tail d₁) (M.head d₁) at c₁
    rw [t₀, e₀] at c₀
    rw [t₁, e₁] at c₁
    exact R.endsNe ((SupportedGraph.selectedEdge_unique (SupportedGraph.selectedEdge_symm c₀) c₁
      (by simp [NamedTest.replace, R.endsNe.symm]) rfl).1)
  have owners := R.split_owners hs L center a b F sphere
  have hdisc := R.spoke_discarded hs L center a b (i := 1) (by decide) (by decide)
  have owner₀ : F.faceOwner sphere (M.face d₀) = R.retained.map.face (R.retained.map.rev R.q) := by
    change F.faceOwner sphere (M.face (M.facePerm (L.spoke 1))) = _
    rw [M.face_facePerm]
    exact owners.1
  have owner₁ : F.faceOwner sphere (M.face d₁) = R.retained.map.face (R.retained.map.rev R.q) := by
    change F.faceOwner sphere (M.face (M.facePerm (L.spoke 2))) = _
    have ht : M.facePerm (M.rev (L.spoke 1)) = L.spoke 2 := fstep 1
    rw [M.face_facePerm, ← ht, M.face_facePerm]
    exact (F.faceOwner_eq_of_reach sphere
      (Relation.EqvGen.rel _ _ (Retained.FillingStep.discarded (S := R.retained) _ hdisc))).symm.trans owners.1
  rcases missing with hm | hm
  · have hne : M.edge (L.spoke 1) ≠ M.edge d₀ := by
      intro he
      rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp he) with he | he
      · exact L.noLoop 1 (t₀.symm.trans ((congrArg M.tail he).symm.trans (L.central 1)))
      · have h := congrArg M.tail he
        change M.tail (L.spoke 1) = M.head d₀ at h
        exact av (e₀.symm.trans (h.symm.trans ((L.central _).trans center)))
    exact F.empty_filling_deficiency_ge_two sphere owners.1 owner₀ hdisc hm hne empty
  · have hne : M.edge (L.spoke 1) ≠ M.edge d₁ := by
      intro he
      rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp he) with he | he
      · exact bv (t₁.symm.trans ((congrArg M.tail he).symm.trans ((L.central _).trans center)))
      · have h := congrArg M.tail he
        change M.tail (L.spoke 1) = M.head d₁ at h
        exact L.noLoop 1 (e₁.symm.trans (h.symm.trans (L.central _)))
    exact F.empty_filling_deficiency_ge_two sphere owners.1 owner₁ hdisc hm hne empty

end FiveMinus.PlaneMap.RotationSystem.Restored
