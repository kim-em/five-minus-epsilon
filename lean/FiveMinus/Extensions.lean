module

public import FiveMinus.Boundary
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice

@[expose] public section

/-! Extension counts for a graph with a specified, possibly repeated, boundary.
First impose only equality constraints. Each component disjoint from the
boundary has a free colour. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical

variable {V U B Q : Type*}

/-- The free positions of a partially prescribed function. -/
def Free (b : B → U) := {x : U // x ∉ Set.range b}

instance [Finite U] (b : B → U) : Finite (Free b) :=
  inferInstanceAs (Finite {x : U // x ∉ Set.range b})

def Compatible (b : B → U) (c : B → Q) := ∀ i j, b i = b j → c i = c j

def extendFree (b : B → U) (c : B → Q) (w : Free b → Q) (x : U) : Q :=
  if h : x ∈ Set.range b then c h.choose else w ⟨x,h⟩

theorem extendFree_apply {b : B → U} {c : B → Q} (h : Compatible b c)
    (w : Free b → Q) (i : B) : extendFree b c w (b i) = c i := by
  rw [extendFree, dite_eq_left (Set.mem_range_self i)]
  exact h _ _ (Set.mem_range_self i).choose_spec

def assignFree {b : B → U} {c : B → Q} (h : Compatible b c) :
    (Free b → Q) ≃ {f : U → Q // ∀ i, f (b i) = c i} where
  toFun w := ⟨extendFree b c w, extendFree_apply h w⟩
  invFun f x := f.val x.val
  left_inv w := by
    funext x
    exact dite_eq_right x.property
  right_inv f := by
    apply Subtype.ext
    funext x
    change extendFree b c (fun y => f.val y.val) x = f.val x
    by_cases hx : x ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hx
      rw [extendFree_apply h, f.property]
    · exact dite_eq_right hx

theorem countPinned [Finite U] [Finite Q] (b : B → U) (c : B → Q) :
    Nat.card {f : U → Q // ∀ i, f (b i) = c i} =
    if Compatible b c then Nat.card Q ^ Nat.card (Free b) else 0 := by
  split
  next h => rw [← Nat.card_congr (assignFree h), Nat.card_fun]
  next h =>
    have empty : IsEmpty {f : U → Q // ∀ i, f (b i) = c i} :=
      ⟨fun f => h (fun i j he => by rw [← f.property i, he, f.property])⟩
    simp

def Matches (s : Finset (Sym2 V)) (f : V → Q) : Prop :=
  ∀ e ∈ s, (e.map f).IsDiag

def Avoids (s : Finset (Sym2 V)) (f : V → Q) : Prop :=
  ∀ e ∈ s, ¬ (e.map f).IsDiag

def components (s : Finset (Sym2 V)) := fromEdgeSet (s : Set (Sym2 V))

theorem matches_iff (s : Finset (Sym2 V)) (f : V → Q) :
    Matches s f ↔ ∀ u v, (components s).Adj u v → f u = f v := by
  simp only [Matches, components, fromEdgeSet_adj, Finset.mem_coe]
  constructor
  · intro h u v hu
    simpa using h _ hu.1
  · intro h e he
    induction e using Sym2.ind with
    | mk u v =>
      by_cases huv : u = v
      · simp [huv]
      · simpa using h u v ⟨he, huv⟩

theorem Matches.walk {s : Finset (Sym2 V)} {f : V → Q} (h : Matches s f)
    {u v : V} (p : (components s).Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | cons e p ih => exact ((matches_iff _ _).mp h _ _ e).trans ih

def pinnedComponents (s : Finset (Sym2 V)) (b : B → V) (c : B → Q) :
    {f : V → Q // (∀ i, f (b i) = c i) ∧ Matches s f} ≃
      {g : (components s).ConnectedComponent → Q //
        ∀ i, g ((components s).connectedComponentMk (b i)) = c i} where
  toFun f := ⟨ConnectedComponent.lift f.val (fun _ _ p _ => f.property.2.walk p), f.property.1⟩
  invFun g := ⟨g.val ∘ (components s).connectedComponentMk,
    g.property, (matches_iff _ _).mpr fun _ _ e =>
      congrArg g.val (ConnectedComponent.connectedComponentMk_eq_of_adj e)⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    funext x
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    rfl

def traceMap (s : Finset (Sym2 V)) (b : B → V) :=
  (components s).connectedComponentMk ∘ b

theorem countMatches [Finite V] [Finite Q] (s : Finset (Sym2 V)) (b : B → V) (c : B → Q) :
    Nat.card {f : V → Q // (∀ i, f (b i) = c i) ∧ Matches s f} =
    if Compatible (traceMap s b) c then Nat.card Q ^ Nat.card (Free (traceMap s b)) else 0 := by
  rw [Nat.card_congr (pinnedComponents s b c)]
  exact countPinned (traceMap s b) c


theorem free_le [Finite V] (s : Finset (Sym2 V)) (b : B → V) :
    Nat.card (Free (traceMap s b)) ≤ Nat.card V := by
  have h : Nat.card (components s).ConnectedComponent ≤ Nat.card V :=
    Nat.card_le_card_of_surjective (components s).connectedComponentMk Quot.exists_rep
  exact (Nat.card_le_card_of_injective (fun x : Free (traceMap s b) => x.val)
    Subtype.val_injective).trans h

/-- All constraints are expressed on the original names, before any equality contraction. -/
structure Filling (B V : Type*) where
  rim : B → V
  eqs : Finset (Sym2 V)
  neqs : Finset (Sym2 V)

namespace Filling
variable (p : Filling B V)

def Allows (c : B → Q) (f : V → Q) :=
  ((∀ i, f (p.rim i) = c i) ∧ Matches p.eqs f) ∧ Avoids p.neqs f

def count (c : B → Q) := Nat.card {f : V → Q // p.Allows c f}

def links (s : Finset (Sym2 V)) := traceMap (p.eqs ∪ s) p.rim
def power (s : Finset (Sym2 V)) := Nat.card (Free (p.links s))

theorem inclusion [Finite V] [Finite Q] (c : B → Q) :
    (p.count c : ℤ) =
    ∑ s ∈ p.neqs.powerset, (-1 : ℤ) ^ s.card *
      (if Compatible (p.links s) c then (Nat.card Q : ℤ) ^ p.power s else 0) := by
  let X := {f : V → Q // (∀ i, f (p.rim i) = c i) ∧ Matches p.eqs f}
  let _ : Fintype X := Fintype.ofFinite _
  let S (e : Sym2 V) := univ.filter fun f : X => (e.map f.val).IsDiag
  have h : p.count c = (p.neqs.inf fun e => (S e)ᶜ).card := by
    rw [← Nat.card_eq_finsetCard]
    have mem (f : X) : f ∈ p.neqs.inf (fun e => (S e)ᶜ) ↔ Avoids p.neqs f.val := by
      simp [S, mem_inf, Avoids]
    exact Nat.card_congr
      { toFun f := ⟨⟨f.val, f.property.1⟩, (mem _).mpr f.property.2⟩
        invFun f := ⟨f.val.val, f.val.property, (mem _).mp f.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  rw [h, inclusion_exclusion_card_inf_compl]
  refine sum_congr rfl fun s _ => ?_
  have hs : (s.inf S).card =
      Nat.card {f : V → Q // (∀ i, f (p.rim i) = c i) ∧ Matches (p.eqs ∪ s) f} := by
    rw [← Nat.card_eq_finsetCard]
    have mem (f : X) : f ∈ s.inf S ↔ Matches s f.val := by simp [S, mem_inf, Matches]
    have union (f : V → Q) : Matches (p.eqs ∪ s) f ↔ Matches p.eqs f ∧ Matches s f := by
      simp only [Matches, Finset.mem_union]
      grind
    exact Nat.card_congr
      { toFun f := ⟨f.val.val, f.val.property.1, (union _).mpr
          ⟨f.val.property.2, (mem _).mp f.property⟩⟩
        invFun f := ⟨⟨f.val, f.property.1, ((union _).mp f.property.2).1⟩,
          (mem _).mpr ((union _).mp f.property.2).2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  rw [hs, countMatches]
  simp [links, power]
  split <;> simp_all only [↓reduceIte, mul_zero]

end Filling
end FiveMinus
