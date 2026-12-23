module

public import FiveMinus.Alternation
public import FiveMinus.Contour

@[expose] public section

/-! A spanning tree traversal orders the darts. The vertex classes and
the remaining edge pairs are noncrossing in that order. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D}

structure Traversal (M : RotationSystem D) extends M.Stage where
  connected : ∀ x y, rot.SameCycle x y
  num : D ≃ Fin (Fintype.card D)
  next : ∀ x, (num (rot x)).val = ((num x).val + 1) % Fintype.card D

namespace Traversal
variable (S : M.Traversal)

theorem start (T : M.Stage) (h : ∀ x y, T.rot.SameCycle x y) (x : D) :
    ∃ S : M.Traversal, S.toStage = T ∧ (S.num x).val = 0 := by
  have : Nonempty D := ⟨x⟩
  have cyc : T.rot.IsCycleOn (Finset.univ : Finset D) := by
    simp only [Finset.coe_univ]
    exact ⟨Set.bijOn_univ.mpr T.rot.bijective, fun a _ b _ => h a b⟩
  let e : Fin (Fintype.card D) ≃ D :=
    Equiv.ofBijective (fun i => (T.rot ^ i.val) x) (by
      constructor
      · intro i j he
        apply Fin.ext
        exact cyc.injOn_pow_apply (Finset.mem_univ x) i.isLt j.isLt he
      · intro y
        obtain ⟨n,hn,he⟩ := cyc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
        exact ⟨⟨n, by simpa using hn⟩, he⟩)
  refine ⟨⟨T,h,e.symm,?_⟩, rfl, ?_⟩
  case refine_2 =>
    let z : Fin (Fintype.card D) := ⟨0,Fintype.card_pos⟩
    have he : e z = x := by change (T.rot ^ (0 : ℕ)) x = x; simp
    exact congrArg Fin.val (e.symm_apply_eq.mpr he.symm)
  intro y
  obtain ⟨i,rfl⟩ := e.surjective y
  let j : Fin (Fintype.card D) :=
    ⟨(i.val + 1) % Fintype.card D, Nat.mod_lt _ (Fintype.card_pos)⟩
  have eq : T.rot (e i) = e j := by
    change T.rot ((T.rot ^ i.val) x) = (T.rot ^ j.val) x
    rw [← mul_apply, ← pow_succ']
    apply (cyc.pow_apply_eq_pow_apply (Finset.mem_univ x)).mpr
    change (i.val + 1) % Finset.univ.card = j.val % Finset.univ.card
    simp [j]
  rw [eq, e.symm_apply_apply, e.symm_apply_apply]

theorem exists_of_sphere [Nonempty D] (hM : M.Sphere) : Nonempty M.Traversal := by
  obtain ⟨T,h⟩ := Stage.exists_contour hM
  obtain ⟨S,_,_⟩ := start T h (Classical.arbitrary D)
  exact ⟨S⟩

def idx (d : D) := (S.num d).val

theorem idx_inj : Function.Injective S.idx := fun _ _ h => S.num.injective (Fin.ext h)

theorem segment {a b c : D} (ab : S.idx a ≤ S.idx b)
    (outside : S.idx c ≤ S.idx a ∨ S.idx b < S.idx c) :
    (swap a c * S.rot).SameCycle a b := by
  induction b using (measure S.idx).wf.induction with
  | h b ih =>
    by_cases eq : a = b
    · subst b; exact SameCycle.refl _ _
    have ne := S.idx_inj.ne eq
    have hk : S.idx b < Fintype.card D := (S.num b).isLt
    let j : Fin (Fintype.card D) := ⟨S.idx b - 1, by omega⟩
    let i := S.num.symm j
    have hi : S.idx i + 1 = S.idx b := by
      unfold idx i; rw [S.num.apply_symm_apply]; change S.idx b - 1 + 1 = S.idx b; omega
    have ht : S.rot i = b := by
      apply S.idx_inj
      change (S.num (S.rot i)).val = S.idx b
      rw [S.next]
      change (S.idx i + 1) % _ = _
      rw [hi,Nat.mod_eq_of_lt hk]
    have h := (ih i (show S.idx i < S.idx b by omega) (by omega) (by omega)).apply_right
    have bc : b ≠ c := fun e => by subst c; omega
    rw [mul_apply, ht, swap_apply_of_ne_of_ne (Ne.symm eq) bc] at h
    exact h

theorem count [Nonempty D] : orbitCount S.rot = 1 := by
  have h : Subsingleton (Quotient (SameCycle.setoid S.rot)) := ⟨by
    intro x y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound' (S.connected x y)⟩
  rw [orbitCount_def]
  exact Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨Quotient.mk'' (Classical.arbitrary D)⟩⟩

theorem separate (R T : Perm D) (eq : R * T = S.rot)
    (bound : Nat.card D + 2 ≤ orbitCount R + orbitCount T + orbitCount S.rot)
    {a b c d : D} (ab : S.idx a < S.idx b) (bc : S.idx b < S.idx c) (cd : S.idx c < S.idx d)
    (ac : R.SameCycle a c) (bd : R.SameCycle b d) : R.SameCycle a b := by
  have right := S.segment cd.le (Or.inl (ab.trans bc).le)
  rw [swap_comm] at right
  exact Smoothing.separate_perm R T S.rot eq bound
    (fun f _ hf x y => constant_cycle f hf (S.connected x y))
    (fun h => (ab.trans bc).ne (congrArg S.idx h)) ac bd (S.connected a c)
    (S.segment ab.le (.inr bc)) right

theorem vertex_nc {a b c d : D} (ab : S.idx a < S.idx b) (bc : S.idx b < S.idx c)
    (cd : S.idx c < S.idx d) (ac : M.tail a = M.tail c) (bd : M.tail b = M.tail d) :
    M.tail a = M.tail b := by
  have : Nonempty D := ⟨a⟩
  apply M.tail_eq_iff.mpr
  apply S.separate M.rot (M.rot⁻¹ * S.rot) (by simp) _ ab bc cd
    (M.tail_eq_iff.mp ac) (M.tail_eq_iff.mp bd)
  have hLow := S.low
  have := S.count
  omega

theorem edge_nc {a b c d : D} (ab : S.idx a < S.idx b) (bc : S.idx b < S.idx c)
    (cd : S.idx c < S.idx d) (ac : S.rev a = c) (bd : S.rev b = d) : False := by
  have he : S.rev * (S.rev * S.rot) = S.rot := by
    ext x; simp only [mul_apply, S.invol (S.rot x)]
  have h := S.separate S.rev (S.rev * S.rot) he (by
    rw [orbitCount_mul_comm S.rev S.rot, S.face, add_comm _ (orbitCount S.rot), ← add_assoc]
    exact S.bound.ge) ab bc cd ⟨1, by simpa using ac⟩ ⟨1, by simpa using bd⟩
  rcases (S.invol.sameCycle_iff _ _).mp h with e | e
  · exact ab.ne (congrArg S.idx e)
  · exact bc.ne (congrArg S.idx (((S.invol b).symm.trans (congrArg S.rev e.symm)).trans ac))
end Traversal
end FiveMinus.PlaneMap.RotationSystem
