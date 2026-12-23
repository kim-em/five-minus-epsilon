module

public import FiveMinus.TestDraw

@[expose] public section

/-! The attachment tests are supported by collapsing the cycle onto a contact. -/

noncomputable section
namespace FiveMinus.FourCycle

open Finset SimpleGraph

universe u
variable {V : Type*} [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {s : Finset V}
  {rim : Fin k → V} {L : StarEvaluation V}
variable (C : FourCycle G s) (g : Supported.{u} G rim s)
  (hv : ∀ i j, rim i ≠ C.vertex j)

private theorem outside_subset : C.outside.live ⊆ s :=
  fun _ hx => (C.mem_outside.mp hx).1

private theorem outside_ssubset : C.outside.live ⊂ s :=
  (ssubset_iff_of_subset C.outside_subset).mpr
    ⟨C.vertex 0, C.live 0, fun h => (C.mem_outside.mp h).2 (C.mem_vertices.mpr ⟨0,rfl⟩)⟩

include g hv in
private theorem contact_host (p : C.Contact) :
    ∃ H : SimpleGraph V, Supported.{u} H rim C.outside.live ∧
      (∀ x ∈ C.outside.live, ∀ y ∈ C.outside.live, G.Adj x y → H.Adj x y) ∧
      ∀ q : C.Contact, p.val ≠ q.val → H.Adj p.val q.val := by
  let π (x : V) := if x ∈ C.vertices then p.val else x
  have cyc (i : Fin 4) : π (C.vertex i) = p.val := ite_eq_left (C.mem_vertices.mpr ⟨i,rfl⟩)
  have fix (x : V) (hx : x ∈ C.outside.live) : π x = x := ite_eq_right (C.mem_outside.mp hx).2
  have maps (x : V) (hx : x ∈ s) : π x ∈ C.outside.live := by
    change (if x ∈ C.vertices then p.val else x) ∈ C.outside.live
    split
    · exact C.contact_live p
    · exact C.mem_outside.mpr ⟨hx, ‹x ∉ C.vertices›⟩
  have rm (i : Fin k) : rim i ∈ C.outside.live := by
    refine C.mem_outside.mpr ⟨g.rim i, ?_⟩
    rintro h
    obtain ⟨j,hj⟩ := C.mem_vertices.mp h
    exact hv i j hj.symm
  let w (i : Fin 4) : ↥s := ⟨C.vertex i,C.live i⟩
  let z : ↥s := ⟨p.val,C.outside_subset (C.contact_live p)⟩
  obtain ⟨j,hj⟩ := (C.mem_contacts.mp p.property).2
  have image := g.image C.outside_subset rm π maps fix (by
    intro f hf x
    have edge (i : Fin 4) : f (w i) = f (w (i + 1)) :=
      hf _ _ (C.step i) ((cyc i).trans (cyc (i + 1)).symm)
    have eq (i : Fin 4) : f (w i) = f (w 0) := by
      fin_cases i
      · rfl
      · exact (edge 0).symm
      · exact ((edge 0).trans (edge 1)).symm
      · exact (((edge 0).trans (edge 1)).trans (edge 2)).symm
    by_cases hx : x.val ∈ C.vertices
    · obtain ⟨i,hi⟩ := C.mem_vertices.mp hx
      have source : x = w i := Subtype.ext hi.symm
      have target : (⟨π x.val, C.outside_subset (maps _ x.property)⟩ : ↥s) = z := by
        apply Subtype.ext
        change π x.val = p.val
        exact ite_eq_left hx
      rw [target, source]
      exact (eq i).trans ((eq j).symm.trans (hf (w j) z hj ((cyc j).trans (fix _ (C.contact_live p)).symm)))
    · exact congrArg f (Subtype.ext (ite_eq_right hx).symm))
  refine ⟨_, image, ?_, ?_⟩
  · intro x hx y hy hxy
    exact ⟨hxy.ne, ⟨x,C.outside_subset hx⟩, ⟨y,C.outside_subset hy⟩, hxy, fix x hx, fix y hy⟩
  · intro q ne
    obtain ⟨i,hi⟩ := (C.mem_contacts.mp q.property).2
    exact ⟨ne, w i, ⟨q.val,C.outside_subset (C.contact_live q)⟩, hi, cyc i, fix _ (C.contact_live q)⟩

include g hv in
private theorem hosted_contactEvent (p : C.Contact) (E U : Finset C.Contact) :
    (C.contactEvent p E U).Hosted.{u} rim := by
  obtain ⟨H,hH,old,new⟩ := C.contact_host g hv p
  refine ⟨H,hH,?_⟩
  have event {B : Finset C.Contact} {x y : V} (ne : x ≠ y) (hp : x = p.val)
      (hy : y ∈ B.map C.contactEmbedding) : H.Adj x y := by
    obtain ⟨q,_,rfl⟩ := mem_map.mp hy
    subst x
    exact new q ne
  intro x hx y hy ne h
  rcases h with (adj | ⟨hp,ht⟩) | (e | ⟨hp,ht⟩)
  · exact old x hx y hy adj
  · exact event ne hp ht
  · exact False.elim e
  · exact event ne hp ht

include g hv in
/-- Proper supported tests provide the admissibility required by the attachment argument. -/
theorem attachmentPlan_of_supported
    (admit : ∀ t : NamedTest V, t.Hosted.{u} rim → t.live ⊂ s → L.admissible t) :
    C.AttachmentPlan L where
  event p E U := admit _ (C.hosted_contactEvent g hv p E U) C.outside_ssubset

end FiveMinus.FourCycle
