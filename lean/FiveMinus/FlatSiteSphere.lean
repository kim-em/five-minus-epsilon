module

public import FiveMinus.FlatSite
public import FiveMinus.InteriorEuler
public import FiveMinus.PlaneMapConnectivity

@[expose] public section

/-! Removing the core of an exposed flat site leaves a sphere rotation
with the original outside face intact. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure

open Equiv Equiv.Perm Finset SimpleGraph TauCeti Certificate
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}
  {S : FlatSite P} (X : S.Exposure)

include X in
theorem cover (hs : M.SimpleEdges) (x : M.Vertex) (hx : x ∉ Set.range S.core) :
    ∃ v, S.retained.vertexEmbedding v = x := by
  obtain ⟨d, hd⟩ := M.tail_surjective x
  apply (S.retained.vertexEmbedding_range x).mpr
  by_cases hh : M.head d ∈ Set.range S.core
  · obtain ⟨i, hi⟩ := hh
    have hEdge : M.underlyingGraph.Adj (S.core i) x := by
      rw [hi, ← hd]
      exact (show M.underlyingGraph.Adj (M.tail d) (M.head d) from ⟨hs.noLoop _, d, rfl, rfl⟩).symm
    obtain ⟨j, _, hj⟩ := (X.external i x hx).mp hEdge
    exact ⟨(X.r j.rev).val, hj⟩
  · exact ⟨⟨d, hd.symm ▸ hx, hh⟩, hd⟩

include X in
private theorem connected (hs : M.SimpleEdges) : S.retained.map.Connected := by
  let R := S.retained
  let r₀ := (X.r 0).val
  let label (x : M.Vertex) : R.map.Component :=
    if h : x ∉ Set.range S.core then R.map.vertexComponent (X.cover hs x h).choose
    else R.map.component r₀
  have label_tail (d : R.Dart) : label (M.tail d.val) = R.map.component d := by
    have hd : M.tail d.val ∉ Set.range S.core := d.property.1
    simp only [label, dite_eq_left hd]
    have he : (X.cover hs (M.tail d.val) hd).choose = R.map.tail d :=
      R.vertexEmbedding.injective ((X.cover hs (M.tail d.val) hd).choose_spec.trans
        (R.vertexEmbedding_tail d).symm)
    rw [he, R.map.vertexComponent_tail]
  have atCore (i : Fin 10) (x : M.Vertex) (hx : x ∉ Set.range S.core)
      (h : M.underlyingGraph.Adj (S.core i) x) : label x = label (S.core i) := by
    obtain ⟨j, _, hj⟩ := (X.external i x hx).mp h
    rw [show label (S.core i) = R.map.component r₀ by
      simp only [label, dite_eq_right (not_not_intro (Set.mem_range_self i))]]
    exact (hj.symm ▸ label_tail (X.r j.rev).val).trans
      (R.map.same_component_of_sameFace
        (R.map.face_eq_iff.mp ((X.r j.rev).property.trans (X.r 0).property.symm)))
  have onEdge {x y : M.Vertex} (h : M.underlyingGraph.Adj x y) : label x = label y := by
    by_cases hx : x ∈ Set.range S.core
    · by_cases hy : y ∈ Set.range S.core
      · simp only [label, dite_eq_right (not_not_intro hx), dite_eq_right (not_not_intro hy)]
      · obtain ⟨i, rfl⟩ := hx
        exact (atCore i y hy h).symm
    · by_cases hy : y ∈ Set.range S.core
      · obtain ⟨i, rfl⟩ := hy
        exact atCore i x hx h.symm
      · obtain ⟨_, d, rfl, rfl⟩ := h
        let a : R.Dart := ⟨d, hx, hy⟩
        exact (label_tail a).trans ((R.map.component_eq_rev a).symm.trans
          (label_tail (R.map.rev a)).symm)
  have constant {x y : M.Vertex} (w : M.underlyingGraph.Walk x y) : label x = label y := by
    induction w with
    | nil => rfl
    | cons h w ih => exact (onEdge h).trans ih
  intro a b
  obtain ⟨w⟩ := M.preconnected_of_connected P.sphere.1 hs (M.tail a.val) (M.tail b.val)
  exact (label_tail a).symm.trans ((constant w).trans (label_tail b))

private theorem patch_constant {A : Type*} (g : Fin 10 → A)
    (hg : ∀ i j, (i, j) ∈ patchEdges ∨ (j, i) ∈ patchEdges → g i = g j) (i : Fin 10) :
    g i = g 0 := by
  have h1 : g 1 = g 0 := hg 1 0 (by decide)
  have h2 : g 2 = g 0 := (hg 2 1 (by decide)).trans h1
  have h3 : g 3 = g 0 := (hg 3 2 (by decide)).trans h2
  have h4 : g 4 = g 0 := (hg 4 3 (by decide)).trans h3
  have h5 : g 5 = g 0 := (hg 5 4 (by decide)).trans h4
  have h6 : g 6 = g 0 := (hg 6 5 (by decide)).trans h5
  have h7 : g 7 = g 0 := hg 7 0 (by decide)
  have h8 : g 8 = g 0 := (hg 8 2 (by decide)).trans h2
  have h9 : g 9 = g 0 := hg 9 0 (by decide)
  fin_cases i
  · rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

include X in
private theorem deleted_faces_bound (τ : Perm D)
    (hτ : ∀ d, d ∉ S.retained.darts → τ d = M.rev d) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {M.facePerm, τ}) D) ≤
      S.retained.intact.card + 1 := by
  let R := S.retained
  let K := Subgroup.closure {M.facePerm, τ}
  let F := MulAction.orbitRel.Quotient K D
  let label (d : D) : F := Quotient.mk'' d
  have inv (g : Perm D) (hg : g ∈ K) (d : D) : label (g d) = label d :=
    Quotient.eq''.mpr ⟨⟨g, hg⟩, rfl⟩
  have hf := inv M.facePerm (Subgroup.subset_closure (by simp))
  have hr (d : D) (hd : d ∉ R.darts) : label (M.rev d) = label d :=
    (congrArg label (hτ d hd).symm).trans (inv τ (Subgroup.subset_closure (by simp)) d)
  let ref (i : Fin 10) := (M.tail_surjective (S.core i)).choose
  have href (i : Fin 10) : M.tail (ref i) = S.core i := (M.tail_surjective _).choose_spec
  have at_vertex (i : Fin 10) (d : D) (hd : M.tail d = S.core i) : label d = label (ref i) := by
    let p : Perm {e : D // M.tail e = S.core i} := M.rot.subtypePerm (by simp)
    have h : p.SameCycle ⟨d, hd⟩ ⟨ref i, href i⟩ :=
      sameCycle_subtypePerm.mpr (M.tail_eq_iff.mp (hd.trans (href i).symm))
    apply h.apply_eq_of_apply_eq (f := fun e => label e.val)
    intro a
    change label (M.rot a.val) = label a.val
    have he := hf (M.rev a.val)
    rw [RotationSystem.facePerm, Perm.mul_apply, M.rev_invol] at he
    exact he.trans (hr a.val (fun hm => hm.1 ⟨i, a.property.symm⟩))
  have edge (i j) (h : (i, j) ∈ patchEdges ∨ (j, i) ∈ patchEdges) :
      label (ref i) = label (ref j) := by
    obtain ⟨_, d, hd, he⟩ := (X.internal i j).mpr h
    exact (at_vertex i d hd).symm.trans ((hr d (fun hm => hm.1 ⟨i, hd.symm⟩)).symm.trans
      (at_vertex j (M.rev d) he))
  have lost (d : D) (hd : d ∉ R.darts) : label d = label (ref 0) := by
    by_cases h : M.tail d ∈ Set.range S.core
    · obtain ⟨i, hi⟩ := h
      exact (at_vertex i d hi.symm).trans (patch_constant (label ∘ ref) edge i)
    · have h' : M.head d ∈ Set.range S.core := by
        by_contra he
        exact hd ⟨h, he⟩
      obtain ⟨i, hi⟩ := h'
      exact (hr d hd).symm.trans ((at_vertex i (M.rev d) hi.symm).trans
        (patch_constant (label ∘ ref) edge i))
  let q : Option ↥R.intact → F
    | none => label (ref 0)
    | some f => label (R.intactDart f).val
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨d, rfl⟩ := (show Function.Surjective label from Quotient.mk''_surjective) y
    by_cases h : M.face d ∈ R.intact
    · exact ⟨some ⟨_, h⟩, constant_cycle label hf (M.face_eq_iff.mp (R.intactDart_face _))⟩
    · rw [R.mem_intact] at h
      push Not at h
      obtain ⟨e, he, hen⟩ := h
      exact ⟨none, ((constant_cycle label hf (M.face_eq_iff.mp he.symm)).trans (lost e hen)).symm⟩
  exact (Nat.card_le_card_of_surjective q hq).trans_eq (by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe])

include X in
theorem sphere (hs : M.SimpleEdges) : S.retained.map.Sphere := by
  let R := S.retained
  have h := M.facePerm.orbitCount_add_orbitCount_add_orbitCount_mul_le R.deleted.partialRev
  rw [orbitCount_mul_comm R.deleted.partialRev, R.partial_dual, R.orbitCount_partialFace] at h
  have hc := X.deleted_faces_bound R.deleted.partialRev (fun d hd => by
    rw [Retained.partialRev_apply, ite_eq_left (show d ∈ R.deleted.darts from hd)])
  have hv := R.vertexCount_add_isolated
  have he := R.edge_sum
  have hr := R.deleted.orbitCount_partialRev_add_edgeCount
  have hn : Nat.card D = 2 * M.edgeCount := Nat.card_eq_fintype_card.trans M.card_darts
  have hm := P.sphere.2
  unfold Euler at hm
  change M.faceCount + _ + _ ≤ _ at h
  have hEuler : R.map.faceCount + R.map.edgeCount ≤ R.map.vertexCount + 2 * R.intact.card := by
    dsimp only [R] at *
    omega
  have hConn := X.connected hs
  have hUpper := R.map.euler_le_two hConn
  have hlost : ∃ d, d ∉ R.darts := by
    obtain ⟨d, hd⟩ := M.tail_surjective (S.core 0)
    exact ⟨d, fun h => h.1 ⟨0, hd.symm⟩⟩
  obtain ⟨a, _, ha⟩ := R.outer_exists P.sphere.1 hlost (R.map.component (X.r 0).val)
  have hOuter : 1 ≤ R.outer.card :=
    Finset.card_pos.mpr ⟨R.map.face a, (R.mem_outer _).mpr ⟨a, rfl, ha⟩⟩
  have hface := R.intact_le
  refine ⟨hConn, ?_⟩
  change R.map.Euler = 2
  unfold Euler at *
  omega

private theorem keepsOutside (d : D) (hd : M.face d = P.outside) : d ∈ S.retained.darts := by
  have ht := P.tail_rim hd
  have hh : M.head d ∈ P.rim := M.tail_facePerm d ▸ P.tail_rim ((M.face_facePerm d).trans hd)
  exact ⟨fun ⟨i, hi⟩ => S.off i (hi.symm ▸ ht), fun ⟨i, hi⟩ => S.off i (hi.symm ▸ hh)⟩

include X in
/-- The original front survives deletion of the exposed core. -/
@[no_expose] def front (hs : M.SimpleEdges) {k m : ℕ} (B : Chart P k m) : S.retained.map.Front k where
  sphere := X.sphere hs
  length := B.front.length
  dart := ⟨fun i => ⟨B.front.dart i, keepsOutside (S := S) _ (B.facial i)⟩,
    fun _ _ h => B.front.dart.injective (congrArg Subtype.val h)⟩
  next_dart i j hij := by
    apply Subtype.ext
    have he := B.front.next_dart i j hij
    exact (S.retained.facePerm_val_of_retained _ (he.symm ▸ keepsOutside (S := S) _ (B.facial j))).trans he
  inj := fun _ _ h => B.front.inj (congrArg S.retained.vertexEmbedding h)

@[simp] theorem front_dart_val (hs : M.SimpleEdges) {k m : ℕ} (B : Chart P k m) (i : Fin k) :
    ((X.front hs B).dart i).val = B.front.dart i := (rfl)

end FiveMinus.PlaneMap.RotationSystem.FlatSite.Exposure
