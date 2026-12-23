module

public import FiveMinus.PlaneMap

@[expose] public section

/-! Contract a forest in the rotation system, leaving its darts as
fixed points of the edge permutation. The face permutation is unchanged.
The contracted vertices are exactly the connected sets of marked edges. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {A : Type*}

theorem constant_cycle {σ : Perm D} (f : D → A) (h : ∀ d, f (σ d) = f d)
    {a b : D} (he : σ.SameCycle a b) : f a = f b := by
  obtain ⟨n, hn, hn', rfl⟩ := he.exists_pow_eq σ
  clear he hn hn'
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, h, ← ih]

structure Smoothing (M : RotationSystem D) (label : D → A) where
  rot : Perm D
  rev : Perm D
  face : rot * rev = M.facePerm
  bound : orbitCount rot + orbitCount rev + orbitCount M.facePerm = Nat.card D + 2
  coarser : ∀ {x y}, M.rot.SameCycle x y → rot.SameCycle x y
  labels : ∀ d, label (rot d) = label d
  remains : ∀ d, rev d = M.rev d ∨ rot.SameCycle d (M.rev d)

def startSmoothing (hM : M.Sphere) (label : D → A) (h : ∀ d, label (M.rot d) = label d) :
    M.Smoothing label where
  rot := M.rot
  rev := M.rev
  face := rfl
  bound := by
    have he := hM.2
    unfold Euler at he
    rw [Nat.card_eq_fintype_card, M.card_darts]
    change M.vertexCount + M.edgeCount + M.faceCount = _
    omega
  coarser h := h
  labels := h
  remains _ := Or.inl rfl

namespace Smoothing
variable {label : D → A} (S : M.Smoothing label)

theorem along {x y : D} (h : S.rot.SameCycle x y) : label x = label y :=
  constant_cycle label S.labels h

theorem merge_le {a b : D} (h : ¬ S.rot.SameCycle a b) {x y : D}
    (he : S.rot.SameCycle x y) : (S.rot * swap a b).SameCycle x y := by
  rw [Equiv.mul_swap_eq_swap_mul]
  have hn : ¬ S.rot.SameCycle (S.rot a) (S.rot b) := by
    rwa [sameCycle_apply_left, sameCycle_apply_right]
  exact (sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    (S.rot.injective.mem_periodicPts _) hn).swap_mul_of_sameCycle he

theorem merged {a b : D} (h : ¬ S.rot.SameCycle a b) :
    (S.rot * swap a b).SameCycle a b := by
  have he : (S.rot * swap a b).SameCycle a ((S.rot * swap a b) a) :=
    (SameCycle.refl _ _).apply_right
  rw [mul_apply, swap_apply_left] at he
  exact he.trans (S.merge_le h (SameCycle.refl _ _).apply_left)

def contract (a : D) (he : label a = label (M.rev a))
    (h : ¬ S.rot.SameCycle a (M.rev a)) : M.Smoothing label where
  rot := S.rot * swap a (M.rev a)
  rev := swap a (M.rev a) * S.rev
  face := by rw [mul_assoc, Equiv.swap_mul_self_mul, S.face]
  bound := by
    have eq := (S.remains a).resolve_right h
    have hs : S.rev.SameCycle a (M.rev a) := ⟨1, by simpa using eq⟩
    rw [orbitCount_swap_mul_of_sameCycle (M.rev_ne a).symm hs]
    have := orbitCount_mul_swap_add_one_of_not_sameCycle h
    have := S.bound
    omega
  coarser e := S.merge_le h (S.coarser e)
  labels d := by
    rw [mul_apply, S.labels]
    by_cases ha : d = a
    · rw [ha, swap_apply_left, he]
    by_cases hb : d = M.rev a
    · rw [hb, swap_apply_right, he]
    rw [swap_apply_of_ne_of_ne ha hb]
  remains d := by
    rcases S.remains d with eq | sc
    · rw [mul_apply, eq]
      by_cases ha : d = a
      · exact Or.inr (ha.symm ▸ S.merged h)
      by_cases hb : d = M.rev a
      · right; rw [hb, M.rev_invol a]; exact (S.merged h).symm
      exact Or.inl (swap_apply_of_ne_of_ne
        (fun e => hb (M.rev_invol.injective (e.trans (M.rev_invol a).symm)))
        (M.rev_invol.injective.ne ha))
    · exact Or.inr (S.merge_le h sc)

theorem exists_saturated (hM : M.Sphere) (label : D → A)
    (h : ∀ d, label (M.rot d) = label d) :
    ∃ T : M.Smoothing label, ∀ d, label d = label (M.rev d) → T.rot.SameCycle d (M.rev d) := by
  obtain ⟨T, _, min⟩ := (measure (fun S : M.Smoothing label => orbitCount S.rot)).wf.has_min
    Set.univ ⟨startSmoothing hM label h, trivial⟩
  refine ⟨T, fun a he => ?_⟩
  by_contra hn
  apply min (T.contract a he hn) trivial
  exact (orbitCount_mul_swap_add_one_of_not_sameCycle hn).le

end Smoothing
end FiveMinus.PlaneMap.RotationSystem
