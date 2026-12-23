module

public import FiveMinus.ChargesShortCycles
public import FiveMinus.ChargesSingletonFilling

@[expose] public section

/-! Number a degree-five star in rotation order starting at a given dart. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.FiveSpokes

open Equiv Equiv.Perm Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (hs : M.SimpleEdges)
variable (d : D) (degree : Fintype.card {p : D // M.tail p = M.tail d} = 5)

def star : Finset D := univ.filter fun p => M.tail p = M.tail d

theorem star_cycle : M.rot.IsCycleOn (star (M := M) d : Set D) := by
  constructor
  · refine ⟨?_, M.rot.injective.injOn, ?_⟩
    · intro p hp
      simp only [star, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (M.tail_rot p).trans hp
    · intro p hp
      refine ⟨M.rot.symm p, ?_, M.rot.apply_symm_apply p⟩
      simp only [star, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (M.tail_rot (M.rot.symm p)).symm.trans (by simpa using hp)
  · intro p hp q hq
    simp only [star, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact M.tail_eq_iff.mp (hp.trans hq.symm)

include degree in
theorem star_card : (star (M := M) d).card = 5 := by
  rw [star, ← Fintype.card_subtype]
  exact degree

theorem star_start : d ∈ star (M := M) d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

def numbered : M.FiveSpokes := by
  let p (i : Fin 5) := (M.rot ^ i.val) d
  have ht (i : Fin 5) : M.tail (p i) = M.tail d :=
    M.tail_eq_iff.mpr (show M.rot.SameCycle (p i) d from
      (show M.rot.SameCycle d (p i) from ⟨i.val, by rw [zpow_natCast]⟩).symm)
  have hi : Function.Injective p := by
    intro i j he
    apply Fin.ext
    apply (star_cycle d).injOn_pow_apply (star_start d) _ _ he
    · exact i.isLt.trans_eq (star_card d degree).symm
    · exact j.isLt.trans_eq (star_card d degree).symm
  have h0 : p 0 = d := by simp [p]
  refine ⟨⟨p, hi⟩, ?_, ?_, fun i => (ht i).trans (congrArg M.tail h0).symm, ?_⟩
  · intro i
    have hi1 : (i + 1).val = (i.val + 1) % 5 := rfl
    change M.rot ((M.rot ^ i.val) d) = (M.rot ^ (i + 1).val) d
    rw [hi1, ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hlt : i.val + 1 < 5
    · rw [Nat.mod_eq_of_lt hlt]
    · have he : i.val + 1 = 5 := by omega
      rw [he, Nat.mod_self, pow_zero]
      rw [← star_card d degree]
      exact (star_cycle d).pow_card_apply (star_start d)
  · intro i j h
    exact hi (hs.unique ((ht i).trans (ht j).symm) h)
  · intro i h
    exact hs.noLoop (p i) ((ht i).trans ((congrArg M.tail h0).symm.trans h.symm))

theorem numbered_spoke (i : Fin 5) : (numbered hs d degree).spoke i = (M.rot ^ i.val) d := rfl

@[simp] theorem numbered_origin : (numbered hs d degree).spoke 0 = d := by
  rw [numbered_spoke]
  simp

@[simp] theorem numbered_center : (numbered hs d degree).center = M.tail d :=
  congrArg M.tail (numbered_origin hs d degree)

end FiveMinus.PlaneMap.RotationSystem.FiveSpokes
