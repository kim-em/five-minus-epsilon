module

public import FiveMinus.MinorBoundary
public import FiveMinus.Chords

@[expose] public section

/-! Joining successive equal labels on one boundary preserves the
noncrossing property at a different face. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti SimpleGraph
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {k j : ℕ}

namespace BoundaryOrder
variable (A : M.BoundaryOrder j) (B : M.BoundaryOrder k)

structure Progress (A : M.BoundaryOrder j) (B : M.BoundaryOrder k)
    (F : SimpleGraph (Fin j)) (c : D → Prop) (n : ℕ) where
  N : RotationSystem D
  sphere : N.Sphere
  rev : N.rev = M.rev
  coarse : ∀ x y, M.tail x = M.tail y → N.tail x = N.tail y
  labels : ∀ x, c (N.rot x) = c x
  outer : ∀ a b : Fin k, a.val + 1 = b.val → N.facePerm (B.r a) = B.r b
  done : ∀ a b : Fin j, a.val < n → a < b → F.Adj a b →
    c (A.r a) = c (A.r b) → N.tail (A.r a) = N.tail (A.r b)
  fresh : ∀ a b : Fin j, n ≤ a.val → a < b → F.Adj a b →
    ∀ i t : Fin j, a ≤ i → t ≤ b → i.val + 1 = t.val → N.facePerm (A.r i) = A.r t

def init (F : SimpleGraph (Fin j)) (c : D → Prop) (hc : ∀ d, c (M.rot d) = c d)
    (h : M.Sphere) : Progress A B F c 0 where
  N := M
  sphere := h
  rev := rfl
  coarse _ _ := id
  labels := hc
  outer := B.next
  done _ _ h := by omega
  fresh _ _ _ _ _ i t _ _ e := A.next i t e

def fuse (M : RotationSystem D) (x y : D) : RotationSystem D :=
  {M with rot := swap x y * M.rot}

theorem fuse_face (x y : D) : (fuse M x y).facePerm = swap x y * M.facePerm :=
  mul_assoc _ _ _

theorem fuse_coarse {x y : D} (h : M.tail x ≠ M.tail y) {a b : D}
    (e : M.tail a = M.tail b) : (fuse M x y).tail a = (fuse M x y).tail b :=
  (fuse M x y).tail_eq_iff.mpr
    ((sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (M.rot.injective.mem_periodicPts _)
      (mt M.tail_eq_iff.mpr h)).swap_mul_of_sameCycle (M.tail_eq_iff.mp e))

theorem fuse_sphere (s : M.Sphere) {x y : D} (h : M.tail x ≠ M.tail y)
    (same : M.facePerm.SameCycle x y) : (fuse M x y).Sphere := by
  constructor
  · intro a b
    exact M.eq_of_sameComponent (f := (fuse M x y).component)
      (fun d => (fuse M x y).same_component_of_sameVertex (fuse_coarse h (M.tail_rot d)))
      (fun d => (fuse M x y).component_eq_rev d) (s.1 a b)
  · have hv : (fuse M x y).vertexCount + 1 = M.vertexCount :=
      orbitCount_swap_mul_add_one_of_not_sameCycle (mt M.tail_eq_iff.mpr h)
    have hf : (fuse M x y).faceCount = M.faceCount + 1 := by
      rw [faceCount,fuse_face]
      exact orbitCount_swap_mul_of_sameCycle (fun e => h (congrArg M.tail e)) same
    have he : (fuse M x y).edgeCount = M.edgeCount := rfl
    have hs := s.2
    unfold Euler at *
    omega

namespace Progress
variable {A B} {F : SimpleGraph (Fin j)} {c : D → Prop} {n : ℕ}
  (T : Progress A B F c n)

theorem reach {a b : Fin j} (an : n ≤ a.val) (ab : a < b) (edge : F.Adj a b) :
    T.N.facePerm.SameCycle (A.r a) (A.r b) := by
  suffices ∀ i : Fin j, a ≤ i → i ≤ b → T.N.facePerm.SameCycle (A.r a) (A.r i) from
    this b ab.le le_rfl
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro ai ib
    by_cases e : a = i
    · subst i; exact SameCycle.refl _ _
    let t : Fin j := ⟨i.val - 1,by omega⟩
    have ti : t.val + 1 = i.val := by dsimp [t]; omega
    have h := (ih t (by omega) (by omega) (by omega)).apply_right
    rwa [T.fresh a b an ab edge t i (by omega) ib ti] at h

include T in
theorem advance (dis : ∀ i t, A.r i ≠ B.r t) (ch : Chords F)
    (finish : ∀ ⦃a b d⦄, a < d → b < d → F.Adj a d → F.Adj b d → a = b)
    (start : ∀ ⦃a b d⦄, d < a → d < b → F.Adj d a → F.Adj d b → a = b) :
    Nonempty (Progress A B F c (n+1)) := by
  classical
  by_cases ex : ∃ a b : Fin j, a.val = n ∧ a < b ∧ F.Adj a b ∧ c (A.r a) = c (A.r b) ∧
      T.N.tail (A.r a) ≠ T.N.tail (A.r b)
  case neg =>
    push Not at ex
    refine ⟨T.N,T.sphere,T.rev,T.coarse,T.labels,T.outer,?_,?_⟩
    · intro a b an ab e h
      rcases lt_or_eq_of_le (show a.val ≤ n by omega) with lt|eq
      · exact T.done _ _ lt ab e h
      · exact ex a b eq ab e h
    · exact fun a b h => T.fresh a b (by omega)
  obtain ⟨a,b,an,ab,e,col,ne⟩ := ex
  let N := fuse T.N (A.r a) (A.r b)
  refine ⟨N,fuse_sphere T.sphere ne (T.reach an.ge ab e),T.rev,
    fun x y h => fuse_coarse ne (T.coarse x y h),?_,?_,?_,?_⟩
  · intro x
    change c (swap (A.r a) (A.r b) (T.N.rot x)) = _
    calc
      _ = c (T.N.rot x) := by
        by_cases h : T.N.rot x = A.r a
        · rw [h,swap_apply_left,col]
        by_cases h' : T.N.rot x = A.r b
        · rw [h',swap_apply_right,col]
        rw [swap_apply_of_ne_of_ne h h']
      _ = c x := T.labels x
  · intro i t it
    rw [fuse_face,Perm.mul_apply,T.outer _ _ it]
    exact swap_apply_of_ne_of_ne (dis _ _).symm (dis _ _).symm
  · intro i t il it ed ce
    by_cases h : i = a
    · subst i
      obtain rfl := start ab it e ed
      exact N.tail_eq_iff.mpr (sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (T.N.rot.injective.mem_periodicPts _) (mt T.N.tail_eq_iff.mpr ne))
    exact fuse_coarse ne (T.done i t (by omega) it ed ce)
  · intro i t il it ed u w iu wt uw
    rw [fuse_face,Perm.mul_apply,T.fresh i t (by omega) it ed u w iu wt uw]
    apply swap_apply_of_ne_of_ne (A.r.injective.ne (by omega))
    apply A.r.injective.ne
    intro eq
    subst w
    rcases lt_or_eq_of_le wt with lt|eq
    · exact ch (by omega) (by omega) lt e ed
    · subst t
      exact (show a ≠ i by omega) (finish ab it e ed)
end Progress

theorem chords_crossFree (h : M.Sphere) (dis : ∀ i t, A.r i ≠ B.r t)
    (F : SimpleGraph (Fin j)) (ch : Chords F)
    (finish : ∀ ⦃a b d⦄, a < d → b < d → F.Adj a d → F.Adj b d → a = b)
    (start : ∀ ⦃a b d⦄, d < a → d < b → F.Adj d a → F.Adj d b → a = b) :
    CrossFree (M.underlyingGraph ⊔ F.map (M.tail ∘ A.r)) (M.tail ∘ B.r) := by
  intro c i t x y it tx xy ix ty
  let l := c ∘ M.tail
  have progress (n : ℕ) : Nonempty (Progress A B F l n) := by
    induction n with
    | zero => exact ⟨init A B F l (fun d => congrArg c (M.tail_rot d)) h⟩
    | succ n ih => exact ih.some.advance dis ch finish start
  let T := (progress j).some
  let p : M.Vertex → T.N.Vertex := Quotient.lift T.N.tail
    (fun a b e => T.coarse a b (Quotient.sound e))
  let q : T.N.Vertex → Prop := Quotient.lift l
    (fun _ _ e => constant_cycle l T.labels e)
  have eq (v : M.Vertex) : q (p v) = c v := by
    obtain ⟨a,rfl⟩ := M.tail_surjective v
    rfl
  have edge (a b : Fin j) (e : F.Adj a b) (hc : l (A.r a) = l (A.r b)) :
      T.N.tail (A.r a) = T.N.tail (A.r b) := by
    rcases lt_or_gt_of_ne e.ne with lt|gt
    · exact T.done a b a.isLt lt e hc
    · exact (T.done b a b.isLt gt e.symm hc.symm).symm
  have link {a b} (e : Linked (M.underlyingGraph ⊔ F.map (M.tail ∘ A.r)) c a b) :
      Linked T.N.underlyingGraph q (p a) (p b) := by
    intro f hf
    apply e (f ∘ p)
    intro u v uv same
    rcases uv with ⟨_,d,rfl,rfl⟩ | ⟨_,s,t,st,rfl,rfl⟩
    · by_cases h : p (M.tail d) = p (M.head d)
      · exact congrArg f h
      apply hf _ _ ⟨h,d,rfl,?_⟩
      · exact same
      · change T.N.tail (T.N.rev d) = T.N.tail (M.rev d)
        rw [T.rev]
    · exact congrArg f (edge s t st same)
  let R : T.N.BoundaryOrder k := ⟨B.r,T.outer⟩
  exact R.crossFree T.sphere q it tx xy (link ix) (link ty)

end BoundaryOrder
end FiveMinus.PlaneMap.RotationSystem
