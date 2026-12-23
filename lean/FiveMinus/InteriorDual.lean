module

public import FiveMinus.InteriorFaces
public import FiveMinus.Numbering

@[expose] public section

/-! Deleted edges are exactly the edges incident with the rim. Their duals
join all faces meeting the rim into one component. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc
open Equiv Equiv.Perm Finset TauCeti
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

def core : M.Retained where
  darts := {d | M.tail d ∉ P.rim ∧ M.head d ∉ P.rim}
  rev_mem d := by
    change (M.tail (M.rev d) ∉ P.rim ∧ M.tail (M.rev (M.rev d)) ∉ P.rim) ↔
      M.tail d ∉ P.rim ∧ M.tail (M.rev d) ∉ P.rim
    rw [M.rev_invol,and_comm]

theorem tail_rim {d : D} (h : M.face d = P.outside) : M.tail d ∈ P.rim :=
  mem_image.mpr ⟨⟨d,h⟩,mem_univ _,rfl⟩

theorem lost : ∃ d, d ∉ P.core.darts :=
  ⟨P.first,fun h => h.1 (P.tail_rim (P.mem_boundaryDarts.mp P.first_mem))⟩

theorem along_rim {X : Type*} (f : D → X)
    (hf : ∀ d, f (M.facePerm d) = f d) (hr : ∀ d, d ∉ P.core.darts → f (M.rev d) = f d)
    (x : D) (hx : M.tail x ∈ P.rim) : f x = f P.first := by
  obtain ⟨⟨d,hd⟩,_,eq⟩ := mem_image.mp hx
  have same : M.rot.SameCycle d x := M.tail_eq_iff.mp eq
  have h₀ : f d = f P.first := constant_cycle f hf
    (M.face_eq_iff.mp (hd.trans (P.mem_boundaryDarts.mp P.first_mem).symm))
  obtain ⟨n,_,_,hn⟩ := same.exists_pow_eq M.rot
  rw [← hn]
  suffices ∀ i : ℕ, f ((M.rot ^ i) d) = f P.first from this n
  intro i
  induction i with
  | zero => exact h₀
  | succ i ih =>
    let a := (M.rot ^ i) d
    have ha : M.tail a = M.tail d := M.tail_eq_iff.mpr
      ⟨-(i : ℤ),by simp [a]⟩
    have h := hf (M.rev a)
    rw [facePerm,mul_apply,M.rev_invol,hr a (fun e => e.1 (ha.symm ▸ P.tail_rim hd))] at h
    rw [pow_succ',mul_apply]
    exact h.trans ih

theorem classify {X : Type*} (f : D → X)
    (hf : ∀ d, f (M.facePerm d) = f d) (hr : ∀ d, d ∉ P.core.darts → f (M.rev d) = f d)
    (x : D) (hx : M.face x ∉ P.core.intact) : f x = f P.first := by
  rw [P.core.mem_intact] at hx
  push Not at hx
  obtain ⟨d,hd,bad⟩ := hx
  refine (constant_cycle f hf (M.face_eq_iff.mp hd.symm)).trans ?_
  by_cases h : M.tail d ∈ P.rim
  · exact P.along_rim f hf hr d h
  · exact (hr d bad).symm.trans (P.along_rim f hf hr (M.rev d) (by
      by_contra e
      exact bad ⟨h,e⟩))

theorem dual_components (τ : Perm D) (hτ : ∀ d, d ∉ P.core.darts → τ d = M.rev d) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {M.facePerm,τ}) D) ≤
      P.core.intact.card + 1 := by
  let K := Subgroup.closure {M.facePerm,τ}
  let Q := MulAction.orbitRel.Quotient K D
  let f : D → Q := fun d => Quotient.mk'' d
  have inv (g : Perm D) (hg : g ∈ K) (d : D) : f (g d) = f d :=
    Quotient.eq''.mpr ⟨⟨g,hg⟩,rfl⟩
  have hf := inv M.facePerm (Subgroup.subset_closure (by simp))
  have hr (d : D) (hd : d ∉ P.core.darts) : f (M.rev d) = f d :=
    (congrArg f (hτ d hd).symm).trans (inv τ (Subgroup.subset_closure (by simp)) d)
  let q : Option ↥P.core.intact → Q
    | none => f P.first
    | some i => f (P.core.intactDart i).val
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := (show Function.Surjective f from Quotient.mk''_surjective) y
    by_cases h : M.face x ∈ P.core.intact
    · exact ⟨some ⟨_,h⟩,constant_cycle f hf (M.face_eq_iff.mp (P.core.intactDart_face _))⟩
    · exact ⟨none,(P.classify f hf hr x h).symm⟩
  exact (Nat.card_le_card_of_surjective q sur).trans_eq (by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe])
end FiveMinus.PlaneMap.RotationSystem.Disc
