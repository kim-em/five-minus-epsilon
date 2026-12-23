module

public import FiveMinus.Alternation
public import FiveMinus.Subinsert

@[expose] public section

/-! Reading a face in order yields a noncrossing boundary partition. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti FiveMinus SimpleGraph
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {k : ℕ}

structure BoundaryOrder (M : RotationSystem D) (k : ℕ) where
  r : Fin k ↪ D
  next : ∀ i j : Fin k, i.val + 1 = j.val → M.facePerm (r i) = r j

namespace BoundaryOrder
variable (B : M.BoundaryOrder k)

omit [Fintype D] in
theorem segment {a b c : Fin k} (ab : a ≤ b) (outside : c ≤ a ∨ b < c) :
    (swap (B.r a) (B.r c) * M.facePerm).SameCycle (B.r a) (B.r b) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_cases eq : a = b
    · subst b; exact SameCycle.refl _ _
    let i : Fin k := ⟨b.val - 1, by omega⟩
    have hi : i.val + 1 = b.val := by dsimp [i]; omega
    have h := (ih i (by omega) (by omega) (by omega)).apply_right
    rw [mul_apply, B.next _ _ hi, swap_apply_of_ne_of_ne (B.r.injective.ne (Ne.symm eq))
      (B.r.injective.ne (show b ≠ c by omega))] at h
    exact h

omit [Fintype D] in
theorem face {a b : Fin k} (ab : a ≤ b) : M.facePerm.SameCycle (B.r a) (B.r b) := by
  simpa only [swap_self, ← Equiv.Perm.one_def, one_mul] using B.segment ab (Or.inl (le_refl a))

theorem noncrossing {V : Type*} (sphere : M.Sphere) (v : V ↪ M.Vertex)
    (p : Filling (Fin k) V) (rim : ∀ i, v (p.rim i) = M.tail (B.r i))
    (edges : ∀ x y, s(x,y) ∈ p.eqs ∪ p.neqs → x ≠ y →
      ∃ e, M.tail e = v x ∧ M.head e = v y) : p.NoCrossing := by
  intro t ht a b c d ab bc cd ac bd
  let z := p.eqs ∪ t
  let L := (components z).connectedComponentMk
  let f := Function.extend v L (fun _ => L (p.rim a))
  have fv (x : V) : f (v x) = L x :=
    v.injective.extend_apply L (fun _ => L (p.rim a)) x
  obtain ⟨S, sat⟩ := Smoothing.exists_saturated sphere (f ∘ M.tail) (by simp)
  let g : M.Vertex → Quotient (SameCycle.setoid S.rot) :=
    Quotient.lift (fun x => Quotient.mk'' x) (fun _ _ h => Quotient.sound' (S.coarser h))
  have hg : Matches z (g ∘ v) := by
    apply (matches_iff _ _).mpr
    intro x y he
    have sub : z ⊆ p.eqs ∪ p.neqs := Finset.union_subset_union (by rfl) (Finset.mem_powerset.mp ht)
    obtain ⟨e, hx, hy⟩ := edges x y (sub he.1) he.ne
    have eq : f (M.tail e) = f (M.head e) := by
      rw [hx, hy, fv, fv]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj he
    rw [Function.comp_apply, Function.comp_apply, ← hx, ← hy]
    exact Quotient.sound' (sat e eq)
  have sc {i j : Fin k} (h : p.links t i = p.links t j) :
      S.rot.SameCycle (B.r i) (B.r j) := by
    have h' := hg.descend (x := p.rim i) (y := p.rim j) h
    rw [Function.comp_apply, Function.comp_apply, rim, rim] at h'
    exact Quotient.exact' h'
  have right := B.segment cd.le (Or.inl (ab.trans bc).le)
  rw [swap_comm] at right
  have h := S.along (S.separate sphere.1 (B.r.injective.ne (ab.trans bc).ne)
    (sc ac) (sc bd) (B.face (ab.trans bc).le) (B.segment ab.le (.inr bc)) right)
  simp only [Function.comp_apply, ← rim, fv] at h
  exact h
end BoundaryOrder
end FiveMinus.PlaneMap.RotationSystem
