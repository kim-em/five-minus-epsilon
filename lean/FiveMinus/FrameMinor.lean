module

public import FiveMinus.Exposed

@[expose] public section

/-! Book drawings with exposed boundaries descend to rim-preserving minors. -/
noncomputable section
namespace FiveMinus
open SimpleGraph
open scoped Classical
universe u
variable {A B C : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {K : SimpleGraph C}
    {p : A → B} {q : B → C} {k : ℕ} {b : Fin k → B}

theorem Branches.comp (s : Branches G H p) (t : Branches H K q) :
    Branches G K (q ∘ p) where
  onto := t.onto.comp s.onto
  lift := by
    intro i j e
    obtain ⟨x,y,xy,rfl,rfl⟩ := t.lift e
    obtain ⟨a,b,ab,rfl,rfl⟩ := s.lift xy
    exact ⟨a,b,ab,rfl,rfl⟩
  connected := by
    intro f hf a b e
    choose g hg using s.onto
    have eq (z : A) : f (g (p z)) = f z := s.connected f
      (fun i j h he => hf i j h (congrArg q he)) _ _ (hg _)
    rw [← eq a, ← eq b]
    apply t.connected (f ∘ g) _ (p a) (p b) e
    intro x y xy he
    obtain ⟨i,j,ij,rfl,rfl⟩ := s.lift xy
    exact (eq i).trans ((hf i j ij he).trans (eq j).symm)

def Branches.pull (_s : Branches G H p) (v : C ↪ B) :
    {x // p x ∈ Set.range v} → C := fun x => x.property.choose

theorem Branches.pull_eq (s : Branches G H p) (v : C ↪ B) (x) :
    v (s.pull v x) = p x.val := x.property.choose_spec

theorem Branches.restrict (s : Branches G H p) (v : C ↪ B) (le : K ≤ H.comap v) :
    Branches (G.comap Subtype.val) K (s.pull v) where
  onto := by
    intro c
    obtain ⟨a,ha⟩ := s.onto (v c)
    exact ⟨⟨a,c,ha.symm⟩,v.injective ((s.pull_eq v _).trans ha)⟩
  lift := by
    intro x y e
    obtain ⟨a,b,ab,ha,hb⟩ := s.lift (show H.Adj (v x) (v y) from le e)
    exact ⟨⟨a,x,ha.symm⟩,⟨b,y,hb.symm⟩,ab,v.injective ((s.pull_eq v _).trans ha),
      v.injective ((s.pull_eq v _).trans hb)⟩
  connected := by
    intro f hf x y e
    let g (a : A) := if h : p a ∈ Set.range v then f ⟨a,h⟩ else False
    have eq : p x.val = p y.val :=
      (s.pull_eq v x).symm.trans ((congrArg v e).trans (s.pull_eq v y))
    suffices g x.val = g y.val by simpa only [g, dite_eq_left x.property, dite_eq_left y.property] using this
    refine s.connected g ?_ _ _ eq
    intro i j ij he
    by_cases h : p j ∈ Set.range v
    · have hi : p i ∈ Set.range v := he.symm ▸ h
      simp only [g,dite_eq_left h,dite_eq_left hi]
      exact hf _ _ ij (v.injective ((s.pull_eq v ⟨i,hi⟩).trans (he.trans (s.pull_eq v ⟨j,h⟩).symm)))
    · have hi : p i ∉ Set.range v := he.symm ▸ h
      simp only [g,dite_eq_right hi,dite_eq_right h]

namespace Book.Frame
variable (B₀ : Frame.{u} H b)

def contract (B₀ : Frame.{u} H b) (s : Branches H K q) : Frame.{u} K (q ∘ b) where
  points := B₀.points
  graph := B₀.graph
  layout := B₀.layout
  label := q ∘ B₀.label
  branches := B₀.branches.comp s
  slots := B₀.slots
  exposed := B₀.exposed
  agree := by rw [Function.comp_assoc, B₀.agree]

def restrict (B₀ : Frame.{u} H b) {c : Fin k → C} (v : C ↪ B) (le : K ≤ H.comap v)
    (rim : ∀ i, v (c i) = b i) : Frame.{u} K c := by
  let X := {x // B₀.label x ∈ Set.range v}
  let t : Fin k → X := fun i => ⟨B₀.slots i, c i, (rim i).trans (congrFun B₀.agree i).symm⟩
  let L : Layout (B₀.graph.comap (Subtype.val : X → _)) :=
    ⟨(Function.Embedding.subtype _).trans B₀.layout.coord,
      fun i j => B₀.layout.page i.val j.val, fun i j => B₀.layout.symm _ _,
      fun {_ _ _ _} e f => B₀.layout.uncrossed e f⟩
  exact {
    points := X
    graph := _
    layout := L
    label := B₀.branches.pull v
    branches := B₀.branches.restrict v le
    slots := t
    exposed := ⟨B₀.exposed.increasing, fun {_ _} h e i => B₀.exposed.clear h e i⟩
    agree := funext fun i => v.injective ((B₀.branches.pull_eq v (t i)).trans
      ((congrFun B₀.agree i).trans (rim i).symm)) }
end Book.Frame
end FiveMinus
