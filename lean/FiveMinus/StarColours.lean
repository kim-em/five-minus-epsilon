module

public import FiveMinus.Star
public import FiveMinus.Rim

@[expose] public section

/-! The finite-palette colour counts for named tests and their equality-and-inequality fillings. -/

namespace FiveMinus.NamedTest

open Finset
open scoped Classical

variable {V Q : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Rim names are kept even in a test whose live constraints omit some of them. -/
def support (t : NamedTest V) (b : Fin k → V) : Finset V := t.live ∪ univ.image b

abbrev Alive (t : NamedTest V) (b : Fin k → V) := ↥(t.support b)

omit [Fintype V] in
theorem live_support (t : NamedTest V) (b : Fin k → V) {x : V} (h : x ∈ t.live) :
    x ∈ t.support b := mem_union_left _ h

omit [Fintype V] in
theorem rim_support (t : NamedTest V) (b : Fin k → V) (i : Fin k) : b i ∈ t.support b :=
  mem_union_right _ (mem_image_of_mem b (mem_univ i))

/-- Ignore colours outside the test and the fixed rim by giving those names a default value. -/
def Solution [Inhabited Q] (t : NamedTest V) (b : Fin k → V) (c : Fin k → Q) :=
  {f : V → Q // t.Satisfies f ∧ (∀ i, f (b i) = c i) ∧ ∀ x ∉ t.support b, f x = default}

instance [Inhabited Q] [Finite Q] (t : NamedTest V) (b : Fin k → V) (c : Fin k → Q) :
    Finite (t.Solution b c) := inferInstanceAs (Finite {_f : V → Q // _})

/-- The unordered pairs for a relation imposed on live names. -/
noncomputable def relationPairs (t : NamedTest V) (b : Fin k → V) (r : V → V → Prop) :
    Finset (Sym2 (t.Alive b)) :=
  ((univ : Finset (t.Alive b × t.Alive b)).filter
    (fun p => p.1.val ∈ t.live ∧ p.2.val ∈ t.live ∧ r p.1.val p.2.val)).image
      (fun p => s(p.1,p.2))

/-- Express the constraints of a named test as a filling on its used names. -/
noncomputable def filling (t : NamedTest V) (b : Fin k → V) : Filling (Fin k) (t.Alive b) where
  rim i := ⟨b i, t.rim_support b i⟩
  eqs := t.relationPairs b t.equal
  neqs := t.relationPairs b t.apart

private def extendColour [Inhabited Q] (t : NamedTest V) (b : Fin k → V)
    (f : t.Alive b → Q) (x : V) : Q := if h : x ∈ t.support b then f ⟨x, h⟩ else default

omit [Fintype V] in
private theorem extendColour_live [Inhabited Q] (t : NamedTest V) (b : Fin k → V)
    (f : t.Alive b → Q) (x : t.Alive b) : t.extendColour b f x.val = f x := by
  simp [extendColour, x.property]

omit [Fintype V] in
private theorem matches_pairs_iff [Inhabited Q] (t : NamedTest V) (b : Fin k → V)
    (r : V → V → Prop) (f : t.Alive b → Q) :
    Matches (t.relationPairs b r) f ↔
      ∀ x ∈ t.live, ∀ y ∈ t.live, r x y → t.extendColour b f x = t.extendColour b f y := by
  constructor
  · intro h x hx y hy hr
    let x' : t.Alive b := ⟨x, t.live_support b hx⟩
    let y' : t.Alive b := ⟨y, t.live_support b hy⟩
    have he : s(x',y') ∈ t.relationPairs b r := mem_image.mpr
      ⟨(x', y'), mem_filter.mpr ⟨mem_univ _, hx, hy, hr⟩, rfl⟩
    change t.extendColour b f x'.val = t.extendColour b f y'.val
    simpa only [t.extendColour_live b f x', t.extendColour_live b f y'] using
      (show f x' = f y' from by simpa using h _ he)
  · intro h e he
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp he
    obtain ⟨_, hx, hy, hr⟩ := mem_filter.mp hp
    simpa [t.extendColour_live b f x, t.extendColour_live b f y] using h x.val hx y.val hy hr

omit [Fintype V] in
private theorem avoids_pairs_iff [Inhabited Q] (t : NamedTest V) (b : Fin k → V)
    (r : V → V → Prop) (f : t.Alive b → Q) :
    Avoids (t.relationPairs b r) f ↔
      ∀ x ∈ t.live, ∀ y ∈ t.live, r x y → t.extendColour b f x ≠ t.extendColour b f y := by
  constructor
  · intro h x hx y hy hr
    let x' : t.Alive b := ⟨x, t.live_support b hx⟩
    let y' : t.Alive b := ⟨y, t.live_support b hy⟩
    have he : s(x',y') ∈ t.relationPairs b r := mem_image.mpr
      ⟨(x', y'), mem_filter.mpr ⟨mem_univ _, hx, hy, hr⟩, rfl⟩
    change t.extendColour b f x'.val ≠ t.extendColour b f y'.val
    simpa only [t.extendColour_live b f x', t.extendColour_live b f y'] using
      (show f x' ≠ f y' from by simpa using h _ he)
  · intro h e he
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp he
    obtain ⟨_, hx, hy, hr⟩ := mem_filter.mp hp
    simpa [t.extendColour_live b f x, t.extendColour_live b f y] using h x.val hx y.val hy hr

omit [Fintype V] in
private theorem allows_iff [Inhabited Q] (t : NamedTest V) (b : Fin k → V) (c : Fin k → Q)
    (f : t.Alive b → Q) : (t.filling b).Allows c f ↔ t.Satisfies (t.extendColour b f) ∧
      ∀ i, t.extendColour b f (b i) = c i := by
  unfold Filling.Allows Satisfies filling
  rw [t.matches_pairs_iff, t.avoids_pairs_iff]
  simp only [extendColour, t.rim_support, dite_true]
  tauto

/-- Restriction to live and rim names is a bijection with the filling colourings. -/
@[no_expose] noncomputable def solutionEquiv [Inhabited Q] (t : NamedTest V) (b : Fin k → V) (c : Fin k → Q) :
    {f : t.Alive b → Q // (t.filling b).Allows c f} ≃ t.Solution b c where
  toFun f := by
    have h := (t.allows_iff b c f.val).mp f.property
    exact ⟨t.extendColour b f.val, h.1, h.2, fun x hx => by simp [extendColour, hx]⟩
  invFun f := by
    refine ⟨fun x => f.val x.val, (t.allows_iff b c _).mpr ?_⟩
    have h : t.extendColour b (fun x => f.val x.val) = f.val := by
      funext x
      by_cases hx : x ∈ t.support b
      · simp [extendColour, hx]
      · simp [extendColour, hx, f.property.2.2 x hx]
    simp [h, f.property.1, f.property.2.1]
  left_inv f := by
    apply Subtype.ext
    funext x
    exact t.extendColour_live b f.val x
  right_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ t.support b
    · simp [extendColour, hx]
    · simp [extendColour, hx, f.property.2.2 x hx]

theorem filling_count [Inhabited Q] (t : NamedTest V) (b : Fin k → V) (c : Fin k → Q) :
    (t.filling b).count c = Nat.card (t.Solution b c) := Nat.card_congr (t.solutionEquiv b c)

end FiveMinus.NamedTest
