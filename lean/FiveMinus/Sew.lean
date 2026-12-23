module

public import FiveMinus.RimTraversal

@[expose] public section

/-! Sew two spherical maps along oppositely ordered facial walks. The
vertices are identified one at a time, leaving parallel copies of the
boundary edges. Each identification after the first splits a face. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti
open scoped Classical
universe u v
variable {D : Type u} {E : Type v} [Fintype D] [Fintype E]
    {M : RotationSystem D} {J : RotationSystem E} {k : ℕ}

namespace Sew
variable (A : M.Front k) (B : J.Front k)

def base (M : RotationSystem D) (J : RotationSystem E) : RotationSystem (D ⊕ E) where
  rot := M.rot.sumCongr J.rot
  rev := M.rev.sumCongr J.rev
  rev_invol := by
    rintro (x|x)
    · exact congrArg Sum.inl (M.rev_invol x)
    · exact congrArg Sum.inr (J.rev_invol x)
  rev_ne := by
    rintro (x|x) e
    · exact M.rev_ne x (Sum.inl.inj e)
    · exact J.rev_ne x (Sum.inr.inj e)

def left (A : M.Front k) (i : Fin k) : D ⊕ E := .inl (A.dart i)
def right (B : J.Front k) (i : Fin k) : D ⊕ E := .inr (B.dart i.rev)

def form (M : RotationSystem D) (J : RotationSystem E) (σ : Perm (D ⊕ E)) :
    RotationSystem (D ⊕ E) := {base M J with rot := σ * (base M J).rot}

theorem face_form (σ : Perm (D ⊕ E)) :
    (form M J σ).facePerm = σ * (M.facePerm.sumCongr J.facePerm) := by
  ext x
  cases x <;> rfl

theorem base_euler : (base M J).Euler = M.Euler + J.Euler := by
  unfold Euler vertexCount edgeCount faceCount
  have e : (base M J).facePerm = M.facePerm.sumCongr J.facePerm := by
    ext x
    cases x <;> rfl
  rw [e]
  simp only [base, orbitCount_sumCongr]
  omega

structure Stage (A : M.Front k) (B : J.Front k) (n : ℕ) where
  σ : Perm (D ⊕ E)
  lower : (if n = 0 then 4 else 2 : ℤ) ≤ (form M J σ).Euler
  prev : ∀ i : Fin k, i.val < n → σ (right B i) = left A i
  later : ∀ i : Fin k, n ≤ i.val → σ (left A i) = left A i ∧ σ (right B i) = right B i
  outside : ∀ x, (∀ i, x ≠ left A i) → (∀ i, x ≠ right B i) → σ x = x
  old : ∀ x y, (base M J).rot.SameCycle x y → (form M J σ).rot.SameCycle x y
  paired : ∀ i : Fin k, i.val < n → (form M J σ).rot.SameCycle (left A i) (right B i)
  constant : ∀ f : D ⊕ E → Prop, (∀ i : Fin k, i.val < n → f (left A i) = f (right B i)) →
    ∀ x, f (σ x) = f x

def start : Stage A B 0 where
  σ := 1
  lower := by
    rw [show form M J 1 = base M J by simp [form],base_euler,A.sphere.2,B.sphere.2]
    decide
  prev _ h := by omega
  later _ _ := ⟨rfl,rfl⟩
  outside _ _ _ := rfl
  old _ _ h := h
  paired _ h := by omega
  constant _ _ _ := rfl

namespace Stage
variable {A B} {n : ℕ} (T : Stage A B n) (i : Fin k)

theorem separated (h : n = i.val) :
    ¬ (form M J T.σ).rot.SameCycle (left A i) (right B i) := by
  let f : D ⊕ E → Prop := Sum.elim (fun x => M.tail x = M.tail (A.dart i)) (fun _ => False)
  have inv := T.constant f (by
    intro j hj
    apply propext
    exact iff_false_intro fun e => (show j ≠ i from fun e => by subst j; omega) (A.inj e))
  have hrot (x) : f ((form M J T.σ).rot x) = f x := by
    change f (T.σ ((base M J).rot x)) = _
    rw [inv]
    cases x with
    | inl a => exact congrArg (· = M.tail (A.dart i)) (M.tail_rot a)
    | inr a => rfl
  intro e
  exact (constant_cycle f hrot e).mp rfl

theorem common_face (h : n = i.val) (pos : 0 < n) :
    (form M J T.σ).facePerm.SameCycle (left A i) (right B i) := by
  let j : Fin k := ⟨n - 1, by omega⟩
  have ji : j.val + 1 = i.val := by dsimp [j]; omega
  have rev : i.rev.val + 1 = j.rev.val := by simp only [Fin.val_rev]; omega
  have a : (form M J T.σ).facePerm (right B i) = left A j := by
    rw [face_form,Perm.mul_apply]
    change T.σ (.inr (J.facePerm (B.dart i.rev))) = _
    rw [B.next_dart _ _ rev]
    exact T.prev _ (by dsimp [j]; omega)
  have b : (form M J T.σ).facePerm (left A j) = left A i := by
    rw [face_form,Perm.mul_apply]
    change T.σ (.inl (M.facePerm (A.dart j))) = _
    rw [A.next_dart _ _ ji]
    exact (T.later i h.le).1
  exact SameCycle.symm ⟨2,by rw [show (2 : ℤ) = (↑(2 : ℕ)) by rfl,zpow_natCast,pow_two,
    Perm.mul_apply,a,b]⟩

def step (h : n = i.val) : Stage A B (n + 1) := by
  let x : D ⊕ E := left A i
  let y : D ⊕ E := right B i
  let N := form M J T.σ
  let U := form M J (swap x y * T.σ)
  have sep : ¬ N.rot.SameCycle x y := T.separated i h
  have rot : U.rot = swap x y * N.rot := mul_assoc _ _ _
  have face : U.facePerm = swap x y * N.facePerm := by
    rw [facePerm,rot,mul_assoc]; rfl
  have coarse {a b} (e : N.rot.SameCycle a b) : U.rot.SameCycle a b := by
    rw [rot]
    exact (sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (N.rot.injective.mem_periodicPts _) sep).swap_mul_of_sameCycle e
  refine ⟨swap x y * T.σ, ?_, ?_, ?_, ?_, fun a b e => coarse (T.old a b e), ?_, ?_⟩
  · have hv : U.vertexCount + 1 = N.vertexCount := by
      unfold vertexCount
      rw [rot]
      exact orbitCount_swap_mul_add_one_of_not_sameCycle sep
    have he : U.edgeCount = N.edgeCount := rfl
    have hl : (if n = 0 then 4 else 2 : ℤ) ≤ N.Euler := T.lower
    change (2 : ℤ) ≤ U.Euler
    unfold Euler at *
    by_cases hz : n = 0
    · have hf : N.faceCount ≤ U.faceCount + 1 := by
        unfold faceCount
        rw [face]
        exact N.facePerm.orbitCount_le_orbitCount_swap_mul_add_one x y
      omega
    · have hf : U.faceCount = N.faceCount + 1 := by
        unfold faceCount
        rw [face]
        exact orbitCount_swap_mul_of_sameCycle (show x ≠ y by simp [x,y,left,right])
          (T.common_face i h (Nat.pos_of_ne_zero hz))
      omega
  · intro j hj
    rw [Perm.mul_apply]
    by_cases e : j = i
    · subst j; rw [(T.later i h.le).2]; exact swap_apply_right _ _
    · have lt : j.val < n := by omega
      rw [T.prev j lt]
      exact swap_apply_of_ne_of_ne (by simp [x,left,A.dart.injective.eq_iff,e])
        (by simp [y,left,right])
  · intro j hj
    have ne : j ≠ i := by omega
    rw [Perm.mul_apply,Perm.mul_apply,(T.later j (by omega)).1,(T.later j (by omega)).2]
    exact ⟨swap_apply_of_ne_of_ne (by simp [x,left,A.dart.injective.eq_iff,ne])
      (by simp [y,left,right]),swap_apply_of_ne_of_ne (by simp [x,left,right])
      (by simp [y,right,B.dart.injective.eq_iff,Fin.rev_injective.eq_iff,ne])⟩
  · intro a ha hb
    rw [Perm.mul_apply,T.outside a ha hb]
    exact swap_apply_of_ne_of_ne (ha i) (hb i)
  · intro j hj
    by_cases e : j = i
    · subst j
      change U.rot.SameCycle x y
      rw [rot]
      exact sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (N.rot.injective.mem_periodicPts _) sep
    · exact coarse (T.paired j (by omega))
  · intro f hf a
    have sw (d) : f (swap x y d) = f d := by
      by_cases ex : d = x
      · rw [ex,swap_apply_left]; exact (hf i (by omega)).symm
      by_cases ey : d = y
      · rw [ey,swap_apply_right]; exact hf i (by omega)
      rw [swap_apply_of_ne_of_ne ex ey]
    exact (sw (T.σ a)).trans (T.constant f (fun j hj => hf j (by omega)) a)
end Stage

theorem stages (n : ℕ) (h : n ≤ k) : Nonempty (Stage A B n) := by
  induction n with
  | zero => exact ⟨start A B⟩
  | succ n ih => exact ⟨(ih (by omega)).some.step ⟨n,h⟩ rfl⟩

def done := (stages A B k le_rfl).some
def map := form M J (done A B).σ

theorem matched (i : Fin k) : (map A B).tail (left A i) = (map A B).tail (right B i) :=
  (map A B).tail_eq_iff.mpr ((done A B).paired i i.isLt)

theorem tail_left {a b : D} (h : M.tail a = M.tail b) :
    (map A B).tail (.inl a) = (map A B).tail (.inl b) :=
  (map A B).tail_eq_iff.mpr ((done A B).old _ _
    (sameCycle_sumCongr_inl.mpr (M.tail_eq_iff.mp h)))

theorem tail_right {a b : E} (h : J.tail a = J.tail b) :
    (map A B).tail (.inr a) = (map A B).tail (.inr b) :=
  (map A B).tail_eq_iff.mpr ((done A B).old _ _
    (sameCycle_sumCongr_inr.mpr (J.tail_eq_iff.mp h)))

theorem connected : (map A B).Connected := by
  let N := map A B
  let i : Fin k := ⟨0,by have := A.length; omega⟩
  have l (a : D) : N.component (.inl a) = N.component (left A i) :=
    M.eq_of_sameComponent (f := fun x => N.component (.inl x))
      (fun x => N.same_component_of_sameVertex (tail_left A B (M.tail_rot x)))
      (fun x => N.component_eq_rev (.inl x)) (A.sphere.1 a (A.dart i))
  have r (b : E) : N.component (.inr b) = N.component (left A i) :=
    (J.eq_of_sameComponent (f := fun x => N.component (.inr x))
      (fun x => N.same_component_of_sameVertex (tail_right A B (J.tail_rot x)))
      (fun x => N.component_eq_rev (.inr x)) (B.sphere.1 b (B.dart i.rev))).trans
        (N.same_component_of_sameVertex (matched A B i).symm)
  have all (x) : N.component x = N.component (left A i) := Sum.rec l r x
  exact fun x y => (all x).trans (all y).symm

theorem sphere : (map A B).Sphere := by
  refine ⟨connected A B,le_antisymm ((map A B).euler_le_two (connected A B)) ?_⟩
  have h := (done A B).lower
  rw [ite_eq_right (show k ≠ 0 by have := A.length; omega)] at h
  exact h
end Sew
end FiveMinus.PlaneMap.RotationSystem
