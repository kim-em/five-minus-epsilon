module

public import FiveMinus.ChargesMap
public import FiveMinus.ChargesCritical

@[expose] public section

/-! The single-contact configuration obtained from one outer walk visit. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge.MapNeighbors

open FiveMinus.PlaneMap
open Equiv Equiv.Perm Finset
open scoped Classical

variable {D V O F : Type*} [Fintype D] [Fintype V] [Fintype O] [Fintype F]
variable {C : DiscCounts V O F} {M : RotationSystem D} {J : Identification C M}

omit [Fintype D] [Fintype V] [Fintype F] in
theorem unique_outer_visit {i j : O} (h : C.visit i ∉ repeatedVertices C.visit)
    (he : C.visit j = C.visit i) : i = j := by
  by_contra hne
  have hsub : {i, j} ⊆ (Finset.univ.filter fun o => C.visit o = C.visit i) := by
    intro o ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl
    · simp
    · simp [he]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton] at hc
  apply h
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hc⟩

namespace FaceLayout

variable (A : FaceLayout C M J) (G : InteriorGraph C)

omit [Fintype D] [Fintype O] [Fintype F] in
include G in
theorem single_degree_four {w : V} (hw : w ∈ C.singleFives) : (C.neighbors w).card = 4 := by
  obtain ⟨hd, hc⟩ := mem_singleFives_iff.mp hw
  have := G.degreeEq w
  omega

omit [Fintype V] [Fintype O] [Fintype F] in
theorem card_vertexDarts (v : V) :
    Fintype.card {d : D // J.vertex (M.tail d) = v} = (C.neighbors v).card :=
  (Fintype.card_congr (J.atVertex v)).trans (Fintype.card_coe _)

/-- Start the single-contact link at the outgoing dart of the outer walk. -/
def singleDarts (i : O) (hw : C.visit i ∈ C.singleFives) :
    Fin 4 ≃ {d // J.vertex (M.tail d) = C.visit i} :=
  (finCongr ((card_vertexDarts (J := J) (C.visit i)).trans (single_degree_four G hw)).symm).trans
    (cycleNumberFrom (J.dartRotation (C.visit i)) (J.dartRotation_cyclic (C.visit i))
      ⟨(A.outerDart i).val, (A.visitEq i).symm⟩)

omit [Fintype O] [Fintype F] in
theorem singleDarts_zero (i : O) (hw : C.visit i ∈ C.singleFives) :
    (A.singleDarts G i hw 0).val = (A.outerDart i).val := by
  change (((J.dartRotation (C.visit i)) ^ (0 : ℕ)) ⟨_, (A.visitEq i).symm⟩).val = _
  rw [pow_zero]
  rfl

omit [Fintype O] [Fintype F] in
theorem singleDarts_next (i : O) (hw : C.visit i ∈ C.singleFives) (j : Fin 4) :
    (A.singleDarts G i hw (j + 1)).val = M.rot (A.singleDarts G i hw j).val := by
  let n := Fintype.card {d : D // J.vertex (M.tail d) = C.visit i}
  have hn : n = 4 := (card_vertexDarts (J := J) (C.visit i)).trans (single_degree_four G hw)
  have he : finCongr hn.symm (j + 1) = advance (finCongr hn.symm j) := by
    apply Fin.ext
    simp [advance, Fin.val_add, hn]
  unfold singleDarts
  simp only [Equiv.trans_apply, he]
  exact congrArg Subtype.val (cycleNumberFrom_next _ _ _ (finCongr hn.symm j)).symm

/-- These are the four interior neighbors, in order from the outer-walk
successor back around to the outer-walk predecessor. -/
def singleLink (i : O) (hw : C.visit i ∈ C.singleFives) : Fin 4 ↪ V :=
  ((A.singleDarts G i hw).trans (J.atVertex (C.visit i))).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype O] [Fintype F] in
theorem singleLink_head (i : O) (hw : C.visit i ∈ C.singleFives) (j : Fin 4) :
    A.singleLink G i hw j = J.vertex (M.head (A.singleDarts G i hw j).val) :=
  J.headEq (C.visit i) (A.singleDarts G i hw j)

omit [Fintype O] [Fintype F] in
theorem singleLink_left (i : O) (hw : C.visit i ∈ C.singleFives) :
    C.visit (C.next i) = A.singleLink G i hw 0 := by
  rw [A.visitEq, A.nextEq, M.tail_facePerm, A.singleLink_head, A.singleDarts_zero]

omit [Fintype O] [Fintype F] in
theorem singleLink_right (i : O) (hw : C.visit i ∈ C.singleFives) :
    C.visit (C.next.symm i) = A.singleLink G i hw 3 := by
  let last := (A.singleDarts G i hw 3).val
  have hnext : M.rot last = (A.outerDart i).val := by
    rw [← A.singleDarts_next G i hw 3, show (3 : Fin 4) + 1 = 0 by decide, A.singleDarts_zero]
  have hlast : M.facePerm (M.rev last) = (A.outerDart i).val := by
    change M.rot (M.rev (M.rev last)) = _
    rwa [M.rev_invol]
  have hprev : (A.outerDart (C.next.symm i)).val = M.rev last := by
    apply M.facePerm.injective
    rw [hlast, ← A.nextEq, Equiv.apply_symm_apply]
  rw [A.visitEq, hprev, A.singleLink_head]
  rfl

theorem single_sector_triangle (i : O) (hw : C.visit i ∈ C.singleFives)
    (once : C.visit i ∉ repeatedVertices C.visit) (noLong : C.visit i ∉ C.nontriangular)
    (corners : ∀ f, C.corners f = Finset.univ.image (A.boundary f))
    (j : Fin 4) (hj : j ≠ 0) :
    M.perimeter (M.face (A.singleDarts G i hw j).val) = 3 := by
  let d := (A.singleDarts G i hw j).val
  have hv : J.vertex (M.tail d) = C.visit i := (A.singleDarts G i hw j).property
  apply A.otherTriangle
  · intro h
    let o := A.outerDart.symm ⟨d, h⟩
    have ho : (A.outerDart o).val = d := by simp [o]
    have hw' : C.visit o = C.visit i := (A.visitEq o).trans ((congrArg (fun d => J.vertex (M.tail d)) ho).trans hv)
    have hio : i = o := unique_outer_visit once hw'
    rw [← hio] at ho
    exact hj (by
      apply (A.singleDarts G i hw).injective
      apply Subtype.ext
      exact ho.symm.trans (A.singleDarts_zero G i hw).symm)
  · intro f hf
    let t := (A.faceNumber f).symm ⟨d, hf.symm⟩
    have ht : ((A.faceNumber f) t).val = d := by
      dsimp only [t]
      rw [Equiv.apply_symm_apply]
    apply noLong
    apply Finset.mem_biUnion.mpr
    refine ⟨f, Finset.mem_univ _, ?_⟩
    rw [corners f]
    apply Finset.mem_image.mpr
    exact ⟨t, Finset.mem_univ _, (congrArg (fun d => J.vertex (M.tail d)) ht).trans hv⟩

/-- The required pair of splitting configurations can now be supplied at
the canonical positions in the cyclic link. -/
def singleVisit (i : O) (hw : C.visit i ∈ C.singleFives)
    (atTwo : SplitWitness C (A.singleLink G i hw 0) (A.singleLink G i hw 1) (A.singleLink G i hw 2)
      (C.degree (A.singleLink G i hw 3) = 5))
    (atThree : SplitWitness C (A.singleLink G i hw 1) (A.singleLink G i hw 2) (A.singleLink G i hw 3)
      (C.degree (A.singleLink G i hw 0) = 5)) : SingleVisit C i where
  link := A.singleLink G i hw
  left := A.singleLink_left G i hw
  right := A.singleLink_right G i hw
  atTwo := atTwo
  atThree := atThree

end FaceLayout

end FiveMinus.Discharge.MapNeighbors
