module

public import FiveMinus.ChargesPathCounts

@[expose] public section

/-! Vertex and component accounting under smoothing of the restored path. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.SmoothPath

open Equiv Equiv.Perm Finset
open scoped Classical

variable {D : Type*} {M : RotationSystem D} (P : M.SmoothPath) [Fintype D]

omit [Fintype D] in
theorem center_darts {d : D} (h : M.tail d = M.head P.p) : d = P.q ∨ d = M.rev P.p := by
  have hc : M.rot.SameCycle P.q d := M.tail_eq_iff.mp (P.middleTail.trans h.symm)
  let f (d : D) : Prop := d = P.q ∨ d = M.rev P.p
  have hf (d : D) : f (M.rot d) = f d := by
    apply propext
    change (M.rot d = P.q ∨ M.rot d = M.rev P.p) ↔ d = P.q ∨ d = M.rev P.p
    have h₁ : M.rot d = P.q ↔ d = M.rev P.p :=
      ⟨fun h => M.rot.injective (h.trans P.central₁.symm), fun h => h.symm ▸ P.central₁⟩
    have h₂ : M.rot d = M.rev P.p ↔ d = P.q :=
      ⟨fun h => M.rot.injective (h.trans P.central₂.symm), fun h => h.symm ▸ P.central₂⟩
    rw [h₁, h₂, or_comm]
  have hd : f d := (hc.apply_eq_of_apply_eq hf) ▸ (Or.inl rfl : f P.q)
  exact hd

omit [Fintype D] in
theorem kept_not_center (d : P.Kept) : M.tail d.val ≠ M.head P.p := by
  intro he
  rcases P.center_darts he with h | h
  · exact d.property.2.2.1 h
  · exact d.property.2.1 h

theorem collapse_of_kept_ne_center (d : P.Kept) :
    P.collapse (M.tail d.val) ≠ M.head P.p := by
  unfold collapse
  split
  · exact P.leftCenter.symm
  · exact P.kept_not_center d

omit [Fintype D] in
theorem collapse_ne_right (w : M.Vertex) : P.collapse w ≠ M.head P.q := by
  unfold collapse
  split
  · exact P.distinct
  · assumption

def Vertices := {w : M.Vertex // w ≠ M.head P.p ∧ w ≠ M.head P.q}

instance : Fintype P.Vertices := inferInstanceAs (Fintype {w : M.Vertex // w ≠ M.head P.p ∧ w ≠ M.head P.q})

def vertexEmbedding : P.map.Vertex ↪ P.Vertices where
  toFun := Quotient.lift (fun d : P.Kept => ⟨P.collapse (M.tail d.val),
    P.collapse_of_kept_ne_center d, P.collapse_ne_right _⟩) (fun a b h =>
      Subtype.ext ((P.map_tail_eq_iff a b).mp (Quotient.sound h)))
  inj' := by
    intro a b h
    obtain ⟨x, rfl⟩ := P.map.tail_surjective a
    obtain ⟨y, rfl⟩ := P.map.tail_surjective b
    exact (P.map_tail_eq_iff _ _).mpr (congrArg Subtype.val h)

@[simp] theorem vertexEmbedding_tail (d : P.Kept) :
    (P.vertexEmbedding (P.map.tail d)).val = P.collapse (M.tail d.val) := rfl

theorem vertexEmbedding_surjective : Function.Surjective P.vertexEmbedding := by
  rintro ⟨w, hc, hb⟩
  obtain ⟨d, rfl⟩ := M.tail_surjective w
  by_cases hd : P.kept d
  · refine ⟨P.map.tail ⟨d, hd⟩, Subtype.ext ?_⟩
    rw [P.vertexEmbedding_tail]
    simp [collapse, hb]
  simp only [kept, ne_eq, not_and_or, not_not] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · refine ⟨P.map.tail P.leftPred, Subtype.ext ?_⟩
    rw [P.vertexEmbedding_tail, P.leftPred_tail]
    simp [collapse, P.distinct]
  · exact (hc rfl).elim
  · exact (hc P.middleTail).elim
  · exact (hb rfl).elim

def vertexEquiv : P.map.Vertex ≃ P.Vertices :=
  Equiv.ofBijective P.vertexEmbedding ⟨P.vertexEmbedding.injective, P.vertexEmbedding_surjective⟩

theorem vertexCount : P.map.vertexCount + 2 = M.vertexCount := by
  have hcb : M.head P.p ≠ M.head P.q := P.middleTail.symm.trans_ne P.rightCenter
  have hcard : Fintype.card P.Vertices =
      ((Finset.univ.erase (M.head P.q)).erase (M.head P.p)).card := by
    apply Fintype.card_of_subtype
    intro x
    simp [and_comm]
  rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_univ] at hcard
  · have hSize : 2 ≤ Fintype.card M.Vertex := by
      have hpair : ({M.head P.p, M.head P.q} : Finset M.Vertex).card = 2 := by simp [hcb]
      exact hpair ▸ Finset.card_le_univ _
    rw [P.map.vertexCount_eq, M.vertexCount_eq, Fintype.card_congr P.vertexEquiv, hcard]
    omega
  · exact Finset.mem_univ _
  · exact Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ _⟩

/-- The contraction does not change Euler characteristic. -/
theorem euler : P.map.Euler = M.Euler := by
  have hv := P.vertexCount
  have he := P.edgeCount
  have hf := P.faceCount
  unfold RotationSystem.Euler
  omega

def representative (d : D) : P.Kept := if hd : P.kept d then ⟨d, hd⟩ else P.leftPred

@[simp] theorem representative_kept (d : P.Kept) : P.representative d.val = d := by
  unfold representative
  rw [dite_eq_left (show P.kept d.val from d.property)]

def collapseWithCenter (v : M.Vertex) : M.Vertex :=
  if v = M.head P.p then M.tail P.p else P.collapse v

theorem representative_vertex (d : D) :
    (P.vertexEmbedding (P.map.tail (P.representative d))).val = P.collapseWithCenter (M.tail d) := by
  rw [P.vertexEmbedding_tail]
  by_cases hd : P.kept d
  · simp [representative, hd, collapseWithCenter, P.kept_not_center ⟨d, hd⟩]
  have hp : P.collapse (M.tail P.p) = M.tail P.p := by simp [collapse, P.distinct]
  rw [representative, dite_eq_right hd, P.leftPred_tail, hp]
  simp only [kept, ne_eq, not_and_or, not_not] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simp [collapseWithCenter, hp, P.leftCenter.symm]
  · change M.tail P.p = P.collapseWithCenter (M.head P.p)
    simp [collapseWithCenter]
  · simp [collapseWithCenter, P.middleTail]
  · change M.tail P.p = P.collapseWithCenter (M.head P.q)
    by_cases h : M.head P.q = M.head P.p <;> simp [collapseWithCenter, collapse, h]

theorem connected (hM : M.Connected) : P.map.Connected := by
  let f (d : D) : P.map.Component := P.map.component (P.representative d)
  have hrot : ∀ d, f (M.rot d) = f d := by
    intro d
    apply P.map.same_component_of_sameVertex
    apply P.vertexEmbedding.injective
    apply Subtype.ext
    rw [P.representative_vertex, P.representative_vertex, M.tail_rot]
  have hrev : ∀ d, f (M.rev d) = f d := by
    intro d
    by_cases hd : P.kept d
    · have hr := (P.rev_kept d).mpr hd
      change P.map.component (P.representative (M.rev d)) = P.map.component (P.representative d)
      rw [representative, dite_eq_left hr, representative, dite_eq_left hd]
      exact P.map.component_eq_rev ⟨d, hd⟩
    · change P.map.component (P.representative (M.rev d)) = P.map.component (P.representative d)
      rw [representative, dite_eq_right (fun hr => hd ((P.rev_kept d).mp hr)),
        representative, dite_eq_right hd]
  intro a b
  have he := M.eq_of_sameComponent hrot hrev (hM a.val b.val)
  simpa only [f, P.representative_kept] using he

theorem sphere (hM : M.Sphere) : P.map.Sphere := ⟨P.connected hM.1, P.euler.trans hM.2⟩

end FiveMinus.PlaneMap.RotationSystem.SmoothPath
