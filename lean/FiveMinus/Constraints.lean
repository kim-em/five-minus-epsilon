module

public import FiveMinus.Continuation

@[expose] public section

/-! Reduction of a system of matched and forbidden colour equalities by
contracting one matched pair at a time. Loops on inequality edges give zero. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} {Q W : Type*}

def Solutions (s t : Finset (Sym2 V)) (Q : Type*) :=
  {f : V → Q // Matches s f ∧ Avoids t f}

instance [Finite V] [Finite Q] (s t : Finset (Sym2 V)) : Finite (Solutions s t Q) :=
  inferInstanceAs (Finite {f : V → Q // Matches s f ∧ Avoids t f})

def pairs (π : V → W) (s : Finset (Sym2 V)) := s.image (Sym2.map π)

theorem mem_pairs (π : V → W) (s : Finset (Sym2 V)) (e : Sym2 W) :
    e ∈ pairs π s ↔ ∃ a ∈ s, a.map π = e := mem_image

theorem matches_pairs (π : V → W) (s : Finset (Sym2 V)) (f : W → Q) :
    Matches (pairs π s) f ↔ Matches s (f ∘ π) := by
  simp [Matches, pairs, Sym2.map_map]

theorem avoids_pairs (π : V → W) (s : Finset (Sym2 V)) (f : W → Q) :
    Avoids (pairs π s) f ↔ Avoids s (f ∘ π) := by
  simp [Avoids, pairs, Sym2.map_map]

theorem comp_collapse {a b : V} (ne : a ≠ b) (f : V → Q) (he : f a = f b) :
    (fun x : {x // x ≠ b} => f x.val) ∘ collapse ne = f := by
  funext x
  by_cases h : x = b
  · subst x; exact (congrArg (fun y => f y.val) (collapse_self ne)).trans he
  · exact congrArg (fun y => f y.val) (collapse_of_ne ne h)

def solutionCollapse {s t : Finset (Sym2 V)} {a b : V} (ne : a ≠ b) (edge : s(a,b) ∈ s)
    (Q : Type*) : Solutions s t Q ≃ Solutions (pairs (collapse ne) s) (pairs (collapse ne) t) Q where
  toFun f := by
    have h : f.val a = f.val b := by simpa using f.property.1 _ edge
    exact ⟨fun x => f.val x.val, (matches_pairs _ _ _).mpr (by
      rw [comp_collapse ne _ h]; exact f.property.1), (avoids_pairs _ _ _).mpr (by
      rw [comp_collapse ne _ h]; exact f.property.2)⟩
  invFun f := ⟨f.val ∘ collapse ne, (matches_pairs _ _ _).mp f.property.1,
    (avoids_pairs _ _ _).mp f.property.2⟩
  left_inv f := Subtype.ext (comp_collapse ne _ (by simpa using f.property.1 _ edge))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (collapse_of_ne ne x.property))

theorem components_pairs_le {s : Finset (Sym2 V)} {a b : V} (ne : a ≠ b) :
    components (pairs (collapse ne) s) ≤ (components s).contract a b := by
  intro x y h
  have h' : s(x,y) ∈ pairs (collapse ne) s := h.1
  obtain ⟨p, hp, he⟩ := (mem_pairs _ _ _).mp h'
  induction p using Sym2.ind with
  | mk i j =>
    have hne : collapse ne i ≠ collapse ne j := by
      intro eq
      have : (s(x,y)).IsDiag := by rw [← he]; simpa using eq
      exact h.ne this
    have hi : (components s).Adj i j :=
      ⟨hp, fun hij => hne (congrArg _ hij)⟩
    have hd : ((components s).deleteEdges {s(a,b)}).Adj i j := by
      refine deleteEdges_adj.mpr ⟨hi, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> apply hne <;> simp [ne]
    have hc : ((components s).contract a b).Adj (collapse ne i) (collapse ne j) := by
      simpa only [contractHom_apply] using ((components s).contractHom ne).map_adj hd
    rcases Sym2.eq_iff.mp (show s(collapse ne i,collapse ne j) = s(x,y) from he) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hc
    · exact hc.symm


def noMatchesEquiv {s t : Finset (Sym2 V)}
    (h : ∀ a b, s(a,b) ∈ s → a = b) (hl : ∀ v, s(v,v) ∉ t) (Q : Type*) :
    Solutions s t Q ≃ (components t).Coloring Q where
  toFun f := Coloring.mk f.val fun {v w} e => by
    have he := f.property.2 s(v,w) e.1
    simpa using he
  invFun f := by
    refine ⟨f, (matches_iff _ _).mpr ?_, ?_⟩
    · intro v w e
      exact congrArg f (h v w e.1)
    · intro p hp
      induction p using Sym2.ind with
      | mk i j =>
        have he : (components t).Adj i j :=
          ⟨hp, by intro eq; subst j; exact hl i hp⟩
        simpa using f.valid he
  left_inv _ := rfl
  right_inv _ := rfl

def Represented (n : ℕ) (c : ℕ → ℕ) :=
  ∃ f : ℝ → ℝ, SumBelow.{u} n f ∧ ∀ q : ℕ, f q = c q

theorem represented_constraints (closed : ContractionClosed.{u}) {n : ℕ}
    [Fintype V] (s t : Finset (Sym2 V)) (size : Fintype.card V < n)
    (hp : (components (s ∪ t)).IsPlanar) :
    Represented.{u} n (fun q => Nat.card (Solutions s t (Fin q))) := by
  suffices ∀ m : ℕ, ∀ {W : Type u} [Fintype W] (e d : Finset (Sym2 W)),
      Fintype.card W = m → m < n → (components (e ∪ d)).IsPlanar →
      Represented.{u} n (fun q => Nat.card (Solutions e d (Fin q))) from
    this _ s t rfl size hp
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W inst e d card lt planar
    by_cases h : ∀ a b, s(a,b) ∈ e → a = b
    · by_cases hl : ∀ v, s(v,v) ∉ d
      · have sub : components d ≤ components (e ∪ d) :=
          fun i j hy => ⟨mem_union_right e hy.1, hy.ne⟩
        refine ⟨chrom (components d), .graph _ (card ▸ lt) (planar.mono sub), fun q => ?_⟩
        change chrom (components d) q = (Nat.card (Solutions e d (Fin q)) : ℝ)
        rw [chrom_nat, Nat.card_congr (noMatchesEquiv h hl (Fin q))]
      · push Not at hl
        obtain ⟨v, hv⟩ := hl
        refine ⟨fun _ => 0, .zero, fun q => ?_⟩
        have hempty : IsEmpty (Solutions e d (Fin q)) :=
          ⟨fun f => f.property.2 _ hv (by simp)⟩
        simp
    · push Not at h
      obtain ⟨a,b,hab,ne⟩ := h
      have hlt : Fintype.card {z // z ≠ b} < m :=
        (Fintype.card_subtype_lt (x := b) (by simp)).trans_eq card
      have edge : (components (e ∪ d)).Adj a b := ⟨mem_union_left d hab, ne⟩
      have minor := (closed _ planar edge).mono (components_pairs_le ne)
      let : DecidableEq {z // z ≠ b} := fun a b => Classical.propDecidable (a = b)
      have union (f : W → {z // z ≠ b}) : pairs f (e ∪ d) = pairs f e ∪ pairs f d := by
        ext p
        simp only [mem_pairs, mem_union]
        grind
      rw [union] at minor
      obtain ⟨f,hf,eq⟩ := ih _ hlt (pairs (collapse ne) e) (pairs (collapse ne) d) rfl (hlt.trans lt) minor
      refine ⟨f, hf, fun q => ?_⟩
      exact (eq q).trans (congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (solutionCollapse (t := d) ne hab (Fin q))).symm)
end FiveMinus
