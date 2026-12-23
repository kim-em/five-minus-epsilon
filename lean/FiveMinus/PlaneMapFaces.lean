module

public import FiveMinus.PlaneMapGraph

@[expose] public section

/-! A vertex cut at two occurrences in a facial walk would disconnect a sphere. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm TauCeti
open scoped Classical

universe u

variable {D : Type u} (M : RotationSystem D)

def smooth (a b : D) : RotationSystem D where
  rot := swap a b * M.rot
  rev := M.rev
  rev_invol := M.rev_invol
  rev_ne := M.rev_ne

theorem smooth_facePerm (a b : D) : (M.smooth a b).facePerm = swap a b * M.facePerm := by
  simp only [smooth, facePerm, mul_assoc]

private theorem smooth_rot_of_tail_ne {a b d : D}
    (hab : M.tail a = M.tail b) (hd : M.tail d ≠ M.tail a) :
    (M.smooth a b).rot d = M.rot d := by
  have h₁ : M.rot d ≠ a := fun h => hd ((M.tail_rot d).symm.trans (congrArg M.tail h))
  have h₂ : M.rot d ≠ b := fun h => hd ((M.tail_rot d).symm.trans ((congrArg M.tail h).trans hab.symm))
  exact swap_apply_of_ne_of_ne h₁ h₂

private theorem smooth_component_of_tail_eq {a b d e : D} (hab : M.tail a = M.tail b)
    (hde : M.tail d = M.tail e) (hd : M.tail d ≠ M.tail a) :
    (M.smooth a b).component d = (M.smooth a b).component e := by
  let v := M.tail d
  let p : Perm {x // M.tail x = v} := M.rot.subtypePerm (by simp)
  let lab (x : {x // M.tail x = v}) := (M.smooth a b).component x.val
  have committed (x : {x // M.tail x = v}) : lab (p x) = lab x := by
    change (M.smooth a b).component (M.rot x.val) = _
    rw [← M.smooth_rot_of_tail_ne hab (x.property.symm ▸ hd), (M.smooth a b).component_eq_rot]
  have hc : p.SameCycle ⟨d, rfl⟩ ⟨e, hde.symm⟩ :=
    sameCycle_subtypePerm.mpr (M.tail_eq_iff.mp hde)
  exact hc.apply_eq_of_apply_eq committed

/-- A map whose underlying graph stays connected after deleting any vertex
has simple face boundaries when it lies on a sphere. -/
theorem simpleFace_of_vertex_deletion [Fintype D] (hM : M.Sphere) (hs : M.SimpleEdges)
    (connected : ∀ v, (M.underlyingGraph.induce {w | w ≠ v}).Preconnected)
    (F : M.Face) : M.SimpleFace F := by
  intro a b ha hb hab
  by_contra ne
  let v := M.tail a
  let N := M.smooth a b
  have hn : N.Euler = M.Euler + 2 := by
    have hv := orbitCount_swap_mul_of_sameCycle ne (M.tail_eq_iff.mp hab)
    have hf := orbitCount_swap_mul_of_sameCycle ne (M.face_eq_iff.mp (ha.trans hb.symm))
    change N.vertexCount = M.vertexCount + 1 at hv
    rw [← M.smooth_facePerm] at hf
    change N.faceCount = M.faceCount + 1 at hf
    have he : N.edgeCount = M.edgeCount := rfl
    unfold Euler
    rw [hv, hf, he]
    omega
  let lab (x : {x : M.Vertex // x ≠ v}) : N.Component :=
    N.component (M.tail_surjective x.val).choose
  have lab_eq (d : D) (hd : M.tail d ≠ v) : lab ⟨M.tail d, hd⟩ = N.component d := by
    exact M.smooth_component_of_tail_eq hab (M.tail_surjective (M.tail d)).choose_spec
      (fun he => hd ((M.tail_surjective (M.tail d)).choose_spec.symm.trans he))
  have adjacent {x y : {x : M.Vertex // x ≠ v}}
      (h : (M.underlyingGraph.induce {w | w ≠ v}).Adj x y) : lab x = lab y := by
    obtain ⟨_, d, hx, hy⟩ := h
    change M.tail d = x.val at hx
    change M.tail (M.rev d) = y.val at hy
    have hd : M.tail d ≠ v := hx.symm ▸ x.property
    have he : M.tail (M.rev d) ≠ v := hy.symm ▸ y.property
    have h₁ : x = ⟨M.tail d, hd⟩ := Subtype.ext hx.symm
    have h₂ : y = ⟨M.tail (M.rev d), he⟩ := Subtype.ext hy.symm
    rw [h₁, h₂, lab_eq, lab_eq]
    exact (N.component_eq_rev d).symm
  have same (x y : {x : M.Vertex // x ≠ v}) : lab x = lab y := by
    refine (connected v x y).elim (fun p => ?_)
    induction p with
    | nil => rfl
    | cons h _ ih => exact (adjacent h).trans ih
  have hv (d : D) : ∃ x, lab x = N.component d := by
    by_cases hd : M.tail d = v
    · have he : M.tail (M.rev d) ≠ v := fun e => hs.noLoop d (hd.trans e.symm)
      exact ⟨⟨M.tail (M.rev d), he⟩, (lab_eq _ he).trans (N.component_eq_rev d)⟩
    · exact ⟨⟨M.tail d, hd⟩, lab_eq d hd⟩
  have hc : N.Connected := by
    intro x y
    obtain ⟨x', hx⟩ := hv x
    obtain ⟨y', hy⟩ := hv y
    exact hx.symm.trans ((same x' y').trans hy)
  have he := N.euler_le_two hc
  have hostEuler := hM.2
  omega

/-- A face of perimeter at most two in a simple map forces a singleton vertex rotation. -/
theorem perimeter_ge_three [Fintype D] (hs : M.SimpleEdges)
    (hrot : ∀ d, M.rot d ≠ d) (F : M.Face) : 3 ≤ M.perimeter F := by
  obtain ⟨d, rfl⟩ := M.face_surjective F
  let a : {x // M.face x = M.face d} := ⟨d, rfl⟩
  let b : {x // M.face x = M.face d} := ⟨M.facePerm d, M.face_facePerm d⟩
  let c : {x // M.face x = M.face d} := ⟨M.facePerm (M.facePerm d),
    (M.face_facePerm (M.facePerm d)).trans (M.face_facePerm d)⟩
  have neq₁ : d ≠ M.facePerm d := fun h =>
    hs.noLoop d ((congrArg M.tail h).trans (M.tail_facePerm d))
  have neq₂ : d ≠ M.facePerm (M.facePerm d) := by
    intro h
    have ht := M.tail_facePerm d
    have hh := (M.tail_facePerm (M.facePerm d)).symm.trans (congrArg M.tail h.symm)
    have hrev : M.facePerm d = M.rev d := hs.unique ht
      (hh.trans (congrArg M.tail (M.rev_invol d)).symm)
    exact hrot (M.rev d) hrev
  have h₁ : a ≠ b := fun h => neq₁ (congrArg Subtype.val h)
  have h₂ : a ≠ c := fun h => neq₂ (congrArg Subtype.val h)
  have h₃ : b ≠ c := fun h => neq₁ (M.facePerm.injective (congrArg Subtype.val h))
  have hcard := Finset.card_le_univ ({a, b, c} : Finset {x // M.face x = M.face d})
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h₁, h₂⟩),
    Finset.card_pair h₃] at hcard
  exact hcard

/-- With three or more vertices, connectivity after one deletion rules out a vertex
of degree one. -/
theorem rot_ne_of_vertex_deletion [Fintype D] (hs : M.SimpleEdges)
    (large : 3 ≤ M.vertexCount)
    (connected : ∀ v, (M.underlyingGraph.induce {w | w ≠ v}).Preconnected) (d : D) :
    M.rot d ≠ d := by
  intro h
  let v := M.tail d
  let w := M.head d
  have ne : v ≠ w := hs.noLoop d
  have third : ∃ u : M.Vertex, u ≠ v ∧ u ≠ w := by
    by_contra! ha
    have eq : (Finset.univ : Finset M.Vertex) = {v, w} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h : x = v
      · exact Or.inl h
      · exact Or.inr (ha x h)
    rw [M.vertexCount_eq, ← Finset.card_univ, eq, Finset.card_pair ne] at large
    omega
  obtain ⟨u, huv, huw⟩ := third
  obtain ⟨p, _⟩ := (connected w).exists_isPath ⟨v, ne⟩ ⟨u, huw⟩
  have positive : 0 < p.length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (fun hn => huv (congrArg Subtype.val hn.eq).symm)
  have edge := p.adj_getVert_succ positive
  rw [SimpleGraph.Walk.getVert_zero] at edge
  obtain ⟨_, e, he, hhead⟩ := edge
  have same := M.tail_eq_iff.mp he
  have eq : e = d := same.eq_of_right h
  subst e
  exact (p.getVert 1).property hhead.symm

end FiveMinus.PlaneMap.RotationSystem
