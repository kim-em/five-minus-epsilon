module

public import FiveMinus.Traversal
public import FiveMinus.Book
public import FiveMinus.QuotientDrawing
public import FiveMinus.PlaneMapGraph

@[expose] public section

/-! A spherical rotation system has a continuous drawing. Place one copy
of a vertex at each dart of the tree traversal. Connect consecutive
copies below the line, the remaining edges above, and contract copies. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open SimpleGraph Equiv Equiv.Perm
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D}

namespace Traversal
variable (S : M.Traversal)

def Link (a b : D) := M.tail a = M.tail b ∧
  ∀ x, S.idx a < S.idx x → S.idx x < S.idx b → M.tail a ≠ M.tail x

def graph : SimpleGraph D where
  Adj a b := a ≠ b ∧ (S.rev a = b ∨ S.rot a = b ∨ S.rot b = a ∨
    (S.idx a < S.idx b ∧ S.Link a b) ∨ (S.idx b < S.idx a ∧ S.Link b a))
  symm := ⟨by
    rintro a b ⟨ne,e | e | e | e | e⟩
    · exact ⟨ne.symm, Or.inl ((congrArg S.rev e.symm).trans (S.invol a))⟩
    all_goals exact ⟨ne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem spine (a : D) :
    S.idx (S.rot a) = S.idx a + 1 ∨
    (S.idx (S.rot a) = 0 ∧ S.idx a + 1 = Fintype.card D) := by
  have ha : S.idx a + 1 ≤ Fintype.card D := (S.num a).isLt
  have h : S.idx (S.rot a) = (S.idx a + 1) % Fintype.card D := S.next a
  rcases lt_or_eq_of_le ha with lt | eq
  · exact Or.inl (h.trans (Nat.mod_eq_of_lt lt))
  · exact Or.inr ⟨h.trans (by rw [eq, Nat.mod_self]), eq⟩

theorem link_of_long {a b : D} (h : S.graph.Adj a b) (he : S.rev a ≠ b)
    (long : S.idx a + 1 < S.idx b) (nowrap : 0 < S.idx a ∨ S.idx b + 1 < Fintype.card D) :
    S.Link a b := by
  rcases h.2 with e | e | e | e | e
  · exact (he e).elim
  · have := S.spine a; rw [e] at this; omega
  · have := S.spine b; rw [e] at this; omega
  · exact e.2
  · have := e.1; omega

def layout : Book.Layout S.graph where
  coord := ⟨fun x => S.idx x, Nat.cast_injective.comp S.idx_inj⟩
  page a b := decide (S.rev a = b)
  symm a b := by
    apply decide_eq_decide.mpr
    exact ⟨fun e => (congrArg S.rev e.symm).trans (S.invol a),
      fun e => (congrArg S.rev e.symm).trans (S.invol b)⟩
  uncrossed := by
    intro a c b d h k e ab bc cd
    change (S.idx a : ℝ) < S.idx b at ab
    change (S.idx b : ℝ) < S.idx c at bc
    change (S.idx c : ℝ) < S.idx d at cd
    norm_cast at ab bc cd
    by_cases hac : S.rev a = c
    · have hbd : S.rev b = d := of_decide_eq_true (e.symm.trans (decide_eq_true hac))
      exact S.edge_nc ab bc cd hac hbd
    have hbd : S.rev b ≠ d := fun h' => hac (of_decide_eq_true (e.trans (decide_eq_true h')))
    have hd : S.idx d < Fintype.card D := (S.num d).isLt
    have l := S.link_of_long h hac (by omega) (by omega)
    have r := S.link_of_long k hbd (by omega) (by omega)
    exact l.2 b ab bc (S.vertex_nc ab bc cd l.1 r.1)

theorem chain (f : D → Prop)
    (hf : ∀ x y, S.graph.Adj x y → M.tail x = M.tail y → f x = f y)
    (a b : D) (h : M.tail a = M.tail b) (lt : S.idx a < S.idx b) : f a = f b := by
  suffices ∀ n x y, S.idx y - S.idx x = n → M.tail x = M.tail y →
      S.idx x < S.idx y → f x = f y from this _ a b rfl h lt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y eq he xy
    by_cases h : S.Link x y
    · exact hf _ _ ⟨fun e => xy.ne (congrArg S.idx e), by tauto⟩ he
    have bad := mt (And.intro he) h
    push Not at bad
    obtain ⟨z,xz,zy,hz⟩ := bad
    exact (ih (S.idx z - S.idx x) (by omega) x z rfl hz xz).trans
      (ih (S.idx y - S.idx z) (by omega) z y rfl (hz.symm.trans he) zy)

theorem branches : Branches S.graph M.underlyingGraph M.tail where
  onto := M.tail_surjective
  lift := by
    rintro a b ⟨ne,x,rfl,rfl⟩
    rcases S.clean x with hx | hx
    · have e : S.rot x = M.facePerm x := by
        rw [← S.face,mul_apply,hx]
      have ht : M.tail (S.rot x) = M.head x := by rw [e,M.tail_facePerm]
      exact ⟨x, S.rot x, ⟨fun eq => ne ((congrArg M.tail eq).trans ht), Or.inr (Or.inl rfl)⟩,
        rfl, ht⟩
    · exact ⟨x, M.rev x, ⟨(M.rev_ne x).symm, .inl hx⟩, rfl, rfl⟩
  connected := by
    intro f hf a b he
    rcases lt_trichotomy (S.idx a) (S.idx b) with lt | eq | gt
    · exact S.chain f hf a b he lt
    · exact congrArg f (S.idx_inj eq)
    · exact (S.chain f hf b a he.symm gt).symm

end Traversal

theorem Sphere.planar [Nonempty D] (h : M.Sphere) (closed : ContractionClosed.{u}) :
    M.underlyingGraph.IsPlanar := by
  obtain ⟨S⟩ := Traversal.exists_of_sphere h
  exact S.branches.planar closed ⟨S.layout.drawing⟩
end FiveMinus.PlaneMap.RotationSystem
