module

public import FiveMinus.Smoothing

@[expose] public section

/-! Traverse a spanning tree by contracting darts until one vertex
remains. The uncontracted edges retain their original reversal. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D}

structure Stage (M : RotationSystem D) extends M.Smoothing (fun _ => ()) where
  clean : ∀ x, rev x = x ∨ rev x = M.rev x
  low : Nat.card D + orbitCount rot ≤ orbitCount M.rot + orbitCount (M.rot⁻¹ * rot)

namespace Stage
variable (T : M.Stage)

omit [Fintype D] in
theorem invol : Function.Involutive T.rev := by
  intro x
  rcases T.clean x with e | e
  · rw [e,e]
  rw [e]
  rcases T.clean (M.rev x) with h | h
  · exact (M.rev_ne x (T.rev.injective (h.trans e.symm))).elim
  · exact h.trans (M.rev_invol x)

def step (x : D) (h : ¬ T.rot.SameCycle x (M.rev x)) : M.Stage where
  toSmoothing := T.toSmoothing.contract x rfl h
  clean z := by
    change swap x (M.rev x) (T.rev z) = z ∨ swap x (M.rev x) (T.rev z) = M.rev z
    have he := (T.remains x).resolve_right h
    have he' : T.rev (M.rev x) = x := (congrArg T.rev he.symm).trans (T.invol x)
    by_cases hz : z = x
    · left; rw [hz, he, swap_apply_right]
    by_cases hz' : z = M.rev x
    · left; rw [hz', he', swap_apply_left]
    rw [swap_apply_of_ne_of_ne (fun e => hz' (T.rev.injective (e.trans he'.symm)))
      (fun e => hz (T.rev.injective (e.trans he.symm)))]
    exact T.clean z
  low := by
    change Nat.card D + orbitCount (T.rot * swap x (M.rev x)) ≤
      orbitCount M.rot + orbitCount (M.rot⁻¹ * (T.rot * swap x (M.rev x)))
    rw [← mul_assoc]
    have h₁ := T.low
    have h₂ := orbitCount_mul_swap_add_one_of_not_sameCycle h
    have h₃ := (M.rot⁻¹ * T.rot).orbitCount_le_orbitCount_mul_swap_add_one x (M.rev x)
    omega

def initial (hM : M.Sphere) : M.Stage where
  toSmoothing := startSmoothing hM _ (fun _ => rfl)
  clean _ := Or.inr rfl
  low := by simp [startSmoothing, orbitCount_one, Nat.add_comm]

theorem exists_contour (hM : M.Sphere) : ∃ S : M.Stage, ∀ x y, S.rot.SameCycle x y := by
  obtain ⟨S, _, min⟩ := (measure (fun S : M.Stage => orbitCount S.rot)).wf.has_min
    Set.univ ⟨initial hM, trivial⟩
  have sat (x : D) : S.rot.SameCycle x (M.rev x) := by
    by_contra hn
    apply min (S.step x hn) trivial
    exact (orbitCount_mul_swap_add_one_of_not_sameCycle hn).le
  refine ⟨S, fun x y => ?_⟩
  let f : D → Quotient (SameCycle.setoid S.rot) := Quotient.mk'' 
  exact Quotient.exact' (M.eq_of_sameComponent (f := f)
    (fun d => Quotient.sound' (S.coarser (SameCycle.refl _ _).apply_left))
    (fun d => Quotient.sound' (sat d).symm) (hM.1 x y))
end Stage
end FiveMinus.PlaneMap.RotationSystem
