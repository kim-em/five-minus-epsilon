module

public import FiveMinus.Smoothing

@[expose] public section

/-! In a spherical rotation system, two distinct contracted vertices
cannot have alternating incidences on a single face. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Smoothing
open Equiv Equiv.Perm TauCeti
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {A : Type*}
  {label : D → A} (S : M.Smoothing label)

theorem connected (hM : M.Connected) {B : Type*} (f : D → B)
    (hr : ∀ x, f (S.rot x) = f x) (hf : ∀ x, f (M.facePerm x) = f x)
    (x y : D) : f x = f y := by
  have hr' (z : D) : f (M.rot z) = f z :=
    constant_cycle f hr (S.coarser (SameCycle.refl _ _).apply_left)
  exact M.eq_of_sameComponent hr' (fun z => (hr' (M.rev z)).symm.trans (hf z)) (hM x y)

omit [Fintype D] in
theorem remove_swap {B : Type*} {f : D → B} {a c : D} {σ : Perm D}
    (h : ∀ z, f ((swap a c * σ) z) = f z) (e : f a = f c) (z : D) :
    f (σ z) = f z := by
  rw [← h z, mul_apply]
  by_cases ha : σ z = a
  · rw [ha, swap_apply_left, e]
  by_cases hc : σ z = c
  · rw [hc, swap_apply_right, e]
  rw [swap_apply_of_ne_of_ne ha hc]

theorem separate_perm (R T F : Perm D) (eq : R * T = F)
    (bound : orbitCount R + orbitCount T + orbitCount F ≥ Nat.card D + 2)
    (conn : ∀ {B : Type u} (f : D → B), (∀ z, f (R z) = f z) → (∀ z, f (F z) = f z) →
      ∀ x y, f x = f y) {a b c d : D} (ne : a ≠ c)
    (ac : R.SameCycle a c) (bd : R.SameCycle b d) (fac : F.SameCycle a c)
    (left : (swap a c * F).SameCycle a b)
    (right : (swap a c * F).SameCycle c d) : R.SameCycle a b := by
  by_contra hn
  let ρ := swap a c * R
  let K := Subgroup.closure {ρ, T}
  let B := MulAction.orbitRel.Quotient K D
  let f : D → B := fun x => Quotient.mk'' x
  have hr (z : D) : f (ρ z) = f z :=
    Quotient.sound' (show ∃ g : K, g • z = ρ z from
      ⟨⟨ρ, Subgroup.subset_closure (by simp)⟩, rfl⟩)
  have hf (z : D) : f ((swap a c * F) z) = f z := by
    rw [← eq, ← mul_assoc, mul_apply, hr]
    exact Quotient.sound' (show ∃ g : K, g • z = T z from
      ⟨⟨T, Subgroup.subset_closure (by simp)⟩, rfl⟩)
  have hbd : ρ.SameCycle b d := by
    have h : (swap a c * ρ).SameCycle b d := by
      unfold ρ; rw [swap_mul_self_mul]; exact bd
    rcases h.sameCycle_or_of_swap_mul with e | ⟨e, _⟩
    · exact e
    · have hs {z} (hz : ρ.SameCycle b z) : R.SameCycle b z := by
        rcases hz.sameCycle_or_of_swap_mul with s | ⟨s,t⟩
        · exact s
        exact ((s.elim id (fun u => u.trans ac.symm)).trans
          (t.elim id (fun u => u.trans ac.symm)).symm)
      exact (hn (e.elim (fun u => (hs u).symm) (fun u => ac.trans (hs u).symm))).elim
  have he : f a = f c := (constant_cycle f hf left).trans
    ((constant_cycle f hr hbd).trans (constant_cycle f hf right).symm)
  have hcard : Nat.card B ≤ 1 := by
    have hs : Subsingleton B := ⟨by
      intro x y
      obtain ⟨x,rfl⟩ := Quotient.exists_rep x
      obtain ⟨y,rfl⟩ := Quotient.exists_rep y
      exact conn f (remove_swap hr he) (remove_swap hf he) x y⟩
    let : Fintype B := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hs
  have h := ρ.orbitCount_add_orbitCount_add_orbitCount_mul_le T
  rw [orbitCount_mul_comm T ρ] at h
  change orbitCount ρ + orbitCount T + orbitCount (ρ * T) ≤ Nat.card D + 2 * Nat.card B at h
  unfold ρ at h
  rw [mul_assoc, eq, orbitCount_swap_mul_of_sameCycle ne ac,
    orbitCount_swap_mul_of_sameCycle ne fac] at h
  omega

theorem separate (hM : M.Connected) {a b c d : D} (ne : a ≠ c)
    (ac : S.rot.SameCycle a c) (bd : S.rot.SameCycle b d) (fac : M.facePerm.SameCycle a c)
    (left : (swap a c * M.facePerm).SameCycle a b)
    (right : (swap a c * M.facePerm).SameCycle c d) : S.rot.SameCycle a b := by
  exact separate_perm S.rot S.rev M.facePerm S.face S.bound.ge
    (fun f => S.connected hM f) ne ac bd fac left right

end FiveMinus.PlaneMap.RotationSystem.Smoothing
