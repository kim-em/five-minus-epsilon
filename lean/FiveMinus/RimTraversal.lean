module

public import FiveMinus.Traversal
public import FiveMinus.Numbering

@[expose] public section

/-! Prescribe the initial segment of the traversal by first contracting
all but the last of the boundary edges, in face order. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D}

namespace Stage
variable (S : M.Stage)

theorem step_fixed (x : D) (h : ¬ S.rot.SameCycle x (M.rev x))
    {z : D} (hz : S.rev z = z) : (S.step x h).rev z = z := by
  have e := (S.remains x).resolve_right h
  have ne : z ≠ x := by
    rintro rfl
    exact M.rev_ne _ (e.symm.trans hz)
  have ne' : z ≠ M.rev x := fun he => ne (S.rev.injective (hz.trans (he.trans e.symm)))
  change swap x (M.rev x) (S.rev z) = z
  rw [hz, swap_apply_of_ne_of_ne ne ne']

theorem extend (hM : M.Sphere) (S : M.Stage) :
    ∃ T : M.Stage, (∀ x y, T.rot.SameCycle x y) ∧ ∀ x, S.rev x = x → T.rev x = x := by
  let P := {T : M.Stage | ∀ x, S.rev x = x → T.rev x = x}
  obtain ⟨T, ht, min⟩ := (measure (fun T : M.Stage => TauCeti.orbitCount T.rot)).wf.has_min
    P ⟨S, fun _ e => e⟩
  have sat (x : D) : T.rot.SameCycle x (M.rev x) := by
    by_contra hn
    apply min (T.step x hn) (fun z hz => T.step_fixed x hn (ht z hz))
    exact (TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hn).le
  refine ⟨T, fun x y => ?_, ht⟩
  let f : D → Quotient (SameCycle.setoid T.rot) := Quotient.mk''
  exact Quotient.exact' (M.eq_of_sameComponent (f := f)
    (fun d => Quotient.sound' (T.coarser (SameCycle.refl _ _).apply_left))
    (fun d => Quotient.sound' (sat d).symm) (hM.1 x y))

theorem unchanged (x : D) (h : ¬ S.rot.SameCycle x (M.rev x)) {a b : D}
    (ha : ¬ S.rot.SameCycle a x) (hb : ¬ S.rot.SameCycle a (M.rev x))
    (e : (S.step x h).rot.SameCycle a b) : S.rot.SameCycle a b := by
  change (S.rot * swap x (M.rev x)).SameCycle a b at e
  rw [Equiv.mul_swap_eq_swap_mul] at e
  rcases e.sameCycle_or_of_swap_mul with u | ⟨u,_⟩
  · exact u
  · simp only [sameCycle_apply_right] at u
    exact (u.elim ha hb).elim
end Stage

/-- A simple directed segment of a facial walk, long enough to expose a rim. -/
structure Front (M : RotationSystem D) (rimLength : ℕ) where
  sphere : M.Sphere
  length : 3 ≤ rimLength
  dart : Fin rimLength ↪ D
  next_dart : ∀ i j : Fin rimLength, i.val + 1 = j.val → M.facePerm (dart i) = dart j
  inj : Function.Injective (M.tail ∘ dart)

namespace Front
variable {k : ℕ} (P : M.Front k)

def boundaryVertex : Fin k ↪ M.Vertex := ⟨_, P.inj⟩

theorem begin_rim (n : ℕ) (hn : n < k) :
    ∃ S : M.Stage, (∀ i : Fin k, i.val < n → S.rev (P.dart i) = P.dart i) ∧
      ∀ i : Fin k, n < i.val → ∀ x, S.rot.SameCycle (P.dart i) x →
        M.tail (P.dart i) = M.tail x := by
  induction n with
  | zero => exact ⟨Stage.initial P.sphere, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ h => M.tail_eq_iff.mpr h⟩
  | succ n ih =>
    obtain ⟨S,hfix,old⟩ := ih (by omega)
    let i : Fin k := ⟨n, by omega⟩
    let j : Fin k := ⟨n+1, hn⟩
    have head : M.head (P.dart i) = M.tail (P.dart j) :=
      (M.tail_facePerm _).symm.trans (congrArg M.tail (P.next_dart i j rfl))
    have step : S.rot.SameCycle (P.dart j) (M.rev (P.dart i)) :=
      S.coarser (M.tail_eq_iff.mp head.symm)
    have ne : ¬ S.rot.SameCycle (P.dart i) (M.rev (P.dart i)) := by
      intro e
      have eq := P.boundaryVertex.injective (show P.boundaryVertex j = P.boundaryVertex i from
        old j (by simp [j]) _ (step.trans e.symm))
      exact Nat.succ_ne_self n (congrArg Fin.val eq)
    refine ⟨S.step (P.dart i) ne, ?_, ?_⟩
    · intro a ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with lt | eq
      · exact S.step_fixed _ ne (hfix a lt)
      · rw [show a = i from Fin.ext eq]
        change swap (P.dart i) (M.rev (P.dart i)) (S.rev (P.dart i)) = _
        rw [(S.remains _).resolve_right ne, swap_apply_right]
    · intro a ha x hx
      apply old a (by omega) x
      apply S.unchanged _ ne _ _ hx
      · intro e
        have eq : a = i := P.inj (old a (by omega) _ e)
        have := congrArg Fin.val eq
        dsimp [i] at this
        omega
      · intro e
        have eq : a = j := P.inj (old a (by omega) _ (e.trans step.symm))
        have := congrArg Fin.val eq
        dsimp [j] at this
        omega

structure StartsAt (T : M.Traversal) : Prop where
  numbered : ∀ i, T.idx (P.dart i) = i.val
  fixed : ∀ i : Fin k, i.val + 1 < k → T.rev (P.dart i) = P.dart i

theorem exists_traversal : ∃ T : M.Traversal, P.StartsAt T := by
  have hk : 3 ≤ k := P.length
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨S,hs,_⟩ := P.begin_rim (k - 1) (by omega)
  obtain ⟨T,ht,keep⟩ := S.extend P.sphere
  obtain ⟨U,hu,hz⟩ := Traversal.start T ht (P.dart z)
  subst T
  have fixed (i : Fin k) (hi : i.val + 1 < k) :
      U.rev (P.dart i) = P.dart i := keep _ (hs i (by omega))
  refine ⟨U, ?_, fixed⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases eq : i.val = 0
    · rw [show i = z from Fin.ext eq]
      exact hz
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    have hj' := ih j (by omega)
    have e : U.rot (P.dart j) = P.dart i := by
      have e := P.next_dart j i hj
      rwa [← U.face,mul_apply, fixed j (by omega)] at e
    have hcard := Fintype.card_le_of_embedding P.dart
    rw [Fintype.card_fin] at hcard
    change (U.num _).val = _
    rw [← e,U.next]
    change (U.idx (P.dart j) + 1) % _ = _
    rw [hj', hj, Nat.mod_eq_of_lt (by omega)]

end Front

def Disc.front (P : M.Disc) : M.Front P.rimLength :=
  ⟨P.sphere, P.length, P.dart, P.next_dart, P.boundaryVertex.injective⟩
end FiveMinus.PlaneMap.RotationSystem
