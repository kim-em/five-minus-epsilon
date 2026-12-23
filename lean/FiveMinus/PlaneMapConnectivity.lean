module

public import FiveMinus.PlaneMapFaces

@[expose] public section

/-! Simple face walks let the heads of successive darts at a vertex
reach each other after the vertex is deleted. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm
open scoped Classical BigOperators

universe u

variable {D : Type u} (M : RotationSystem D)

theorem preconnected_of_connected (hM : M.Connected) (hs : M.SimpleEdges) :
    M.underlyingGraph.Preconnected := by
  intro x y
  obtain ⟨a, rfl⟩ := M.tail_surjective x
  obtain ⟨b, rfl⟩ := M.tail_surjective y
  apply SimpleGraph.ConnectedComponent.eq.mp
  apply M.eq_of_sameComponent
    (f := fun d => M.underlyingGraph.connectedComponentMk (M.tail d)) _ _ (hM a b)
  · intro d
    rw [M.tail_rot]
  · intro d
    symm
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show M.underlyingGraph.Adj (M.tail d) (M.head d) from ⟨hs.noLoop d, d, rfl, rfl⟩)

private theorem perm_const_at_exception {A B : Type*} [Fintype A] (p : Perm A) (f : A → B)
    (a : A) (h : ∀ b, b ≠ a → f (p b) = f b) : f (p a) = f a := by
  let mark (b : A) : ℕ := if f b = f a then 1 else 0
  have sum := Equiv.sum_comp p mark
  have rest : (∑ i ∈ Finset.univ.erase a, mark (p i)) = ∑ i ∈ Finset.univ.erase a, mark i :=
    Finset.sum_congr rfl (fun i hi => by unfold mark; rw [h i (Finset.mem_erase.mp hi).1])
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    rest] at sum
  have he := Nat.add_left_cancel sum
  by_contra hn
  simp [mark, hn] at he

/-- In a connected simple map, simple face boundaries preserve connectivity
after deletion of any single vertex. -/
theorem vertex_deletion_preconnected [Fintype D] (hM : M.Connected) (hs : M.SimpleEdges)
    (simple : ∀ F, M.SimpleFace F) (v : M.Vertex) :
    (M.underlyingGraph.induce {x | x ≠ v}).Preconnected := by
  let K := M.underlyingGraph.induce {x | x ≠ v}
  let label (x : {x : M.Vertex // x ≠ v}) := K.connectedComponentMk x
  have step (d : D) (hd : M.tail d = v) (hr : M.tail (M.rot d) = v) :
      label ⟨M.head (M.rot d), fun h => hs.noLoop (M.rot d) (hr.trans h.symm)⟩ =
        label ⟨M.head d, fun h => hs.noLoop d (hd.trans h.symm)⟩ := by
    let F := M.face (M.rev d)
    let p : Perm {a : D // M.face a = F} := M.facePerm.subtypePerm (by simp)
    let a₀ : {a : D // M.face a = F} := ⟨M.rev d, rfl⟩
    let f (a : {a : D // M.face a = F}) := if h : M.tail a.val ≠ v then
      label ⟨M.tail a.val, h⟩ else
      label ⟨M.head a.val, fun he => hs.noLoop a.val ((not_ne_iff.mp h).trans he.symm)⟩
    have hhead : M.head a₀.val = v := (congrArg M.tail (M.rev_invol d)).trans hd
    have hg (a : {a : D // M.face a = F}) (ha : a ≠ a₀) : f (p a) = f a := by
      have hn : M.head a.val ≠ v := by
        intro he
        apply ha
        apply Subtype.ext
        apply M.facePerm.injective
        exact simple F (by rw [M.face_facePerm]; exact a.property)
          (by simp [F, a₀])
          ((M.tail_facePerm a.val).trans (he.trans (hhead.symm.trans (M.tail_facePerm a₀.val).symm)))
      have hpn : M.tail (p a).val ≠ v := (M.tail_facePerm a.val).symm ▸ hn
      unfold f
      rw [dite_eq_left hpn]
      by_cases ht : M.tail a.val ≠ v
      · rw [dite_eq_left ht]
        have hAdj : K.Adj ⟨M.tail a.val, ht⟩ ⟨M.head a.val, hn⟩ :=
          ⟨hs.noLoop a.val, a.val, rfl, rfl⟩
        exact (congrArg label (Subtype.ext (M.tail_facePerm a.val))).trans
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hAdj).symm
      · rw [dite_eq_right ht]
        exact congrArg label (Subtype.ext (M.tail_facePerm a.val))
    have eq := perm_const_at_exception p f a₀ hg
    have htail : M.tail a₀.val ≠ v := fun h => hs.noLoop d (hd.trans h.symm)
    have hp : (p a₀).val = M.rot d := by
      change M.rot (M.rev (M.rev d)) = M.rot d
      rw [M.rev_invol]
    have ht : ¬ M.tail (p a₀).val ≠ v := by rw [hp, hr]; exact not_ne_iff.mpr rfl
    simp only [f, dite_eq_right ht, dite_eq_left htail] at eq
    exact (congrArg label (Subtype.ext (congrArg M.head hp))).symm.trans eq
  let d₀ := (M.tail_surjective v).choose
  have hd₀ : M.tail d₀ = v := (M.tail_surjective v).choose_spec
  let f (x : M.Vertex) := if h : x ≠ v then label ⟨x, h⟩ else
    label ⟨M.head d₀, fun he => hs.noLoop d₀ (hd₀.trans he.symm)⟩
  have head_eq (d : D) (hd : M.tail d = v) :
      f (M.head d) = f v := by
    let p : Perm {a : D // M.tail a = v} := M.rot.subtypePerm (by simp)
    let lab (a : {a : D // M.tail a = v}) := label
      ⟨M.head a.val, fun h => hs.noLoop a.val (a.property.trans h.symm)⟩
    have fixed (a : {a : D // M.tail a = v}) : lab (p a) = lab a :=
      step a.val a.property (p a).property
    have h : p.SameCycle ⟨d, hd⟩ ⟨d₀, hd₀⟩ :=
      sameCycle_subtypePerm.mpr (M.tail_eq_iff.mp (hd.trans hd₀.symm))
    have hn : M.head d ≠ v := fun he => hs.noLoop d (hd.trans he.symm)
    unfold f
    rw [dite_eq_left hn, dite_eq_right (not_ne_iff.mpr rfl)]
    exact h.apply_eq_of_apply_eq fixed
  have adj {x y : M.Vertex} (h : M.underlyingGraph.Adj x y) : f x = f y := by
    obtain ⟨_, d, rfl, rfl⟩ := h
    by_cases h₁ : M.tail d = v
    · exact (congrArg f h₁).trans (head_eq d h₁).symm
    · by_cases h₂ : M.head d = v
      · have he := head_eq (M.rev d) h₂
        change f (M.tail (M.rev (M.rev d))) = f v at he
        rw [M.rev_invol] at he
        exact he.trans (congrArg f h₂).symm
      · unfold f
        rw [dite_eq_left h₁, dite_eq_left h₂]
        exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (show K.Adj ⟨M.tail d, h₁⟩ ⟨M.head d, h₂⟩ from ⟨hs.noLoop d, d, rfl, rfl⟩)
  intro x y
  apply SimpleGraph.ConnectedComponent.eq.mp
  obtain ⟨p⟩ := M.preconnected_of_connected hM hs x.val y.val
  have apply_eq {a b} (q : M.underlyingGraph.Walk a b) : f a = f b := by
    induction q with
    | nil => rfl
    | cons h _ ih => exact (adj h).trans ih
  have eq := apply_eq p
  change label x = label y
  have hx : f x.val = label x := by
    have h : x.val ≠ v := x.property
    simp only [f, dite_eq_left h]
    rfl
  have hy : f y.val = label y := by
    have h : y.val ≠ v := y.property
    simp only [f, dite_eq_left h]
    rfl
  exact hx.symm.trans (eq.trans hy)

theorem simpleFace_of_perimeter_three [Fintype D] (hs : M.SimpleEdges)
    {F : M.Face} (hF : M.perimeter F = 3) : M.SimpleFace F := by
  intro a b ha hb eq
  let darts : Finset D := Finset.univ.filter (fun d => M.face d = F)
  have card : darts.card = 3 := by
    rw [perimeter, Fintype.card_subtype] at hF
    exact hF
  have isCycle : M.facePerm.IsCycleOn (darts : Set D) := by
    refine ⟨⟨?_, M.facePerm.injective.injOn, ?_⟩, ?_⟩
    · intro d hd
      simpa only [darts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        M.face_facePerm] using hd
    · intro d hd
      obtain ⟨x, rfl⟩ := M.facePerm.surjective d
      exact ⟨x, by simpa only [darts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, M.face_facePerm] using hd, rfl⟩
    · intro d hd e he
      have h₁ : M.face d = F := by simpa [darts] using hd
      have h₂ : M.face e = F := by simpa [darts] using he
      exact M.face_eq_iff.mp (h₁.trans h₂.symm)
  have ha' : a ∈ darts := by simp [darts, ha]
  have hb' : b ∈ darts := by simp [darts, hb]
  obtain ⟨n, hn, h⟩ := isCycle.exists_pow_eq ha' hb'
  rw [card] at hn
  have possibilities : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases possibilities with rfl | rfl | rfl
  · simpa using h
  · have he : M.facePerm a = b := by simpa using h
    exact (hs.noLoop a (eq.trans ((congrArg M.tail he).symm.trans (M.tail_facePerm a)))).elim
  · have hclose := isCycle.pow_card_apply ha'
    rw [card] at hclose
    have he : M.facePerm b = a := by
      rw [← h, ← Equiv.Perm.mul_apply, ← pow_succ', hclose]
    exact (hs.noLoop b (eq.symm.trans ((congrArg M.tail he).symm.trans (M.tail_facePerm b)))).elim

end FiveMinus.PlaneMap.RotationSystem
