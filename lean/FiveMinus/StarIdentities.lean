module

public import FiveMinus.StarColours

@[expose] public section

/-! Finite-palette identities for splitting an event, adjoining a new name, and identifying a
name through an equality. -/

namespace FiveMinus.NamedTest

open Finset
open scoped Classical

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Finite Q] [Inhabited Q] {k : ℕ}
variable (b : Fin k → V) (c : Fin k → Q)

omit [Fintype V] [DecidableEq V] [Finite Q] [Inhabited Q] in
private theorem satisfies_congr_on {t : NamedTest V} {f g : V → Q}
    (h : ∀ x ∈ t.live, f x = g x) : t.Satisfies f ↔ t.Satisfies g := by
  constructor
  · rintro ⟨hn, he⟩
    exact ⟨fun x hx y hy hh => h x hx ▸ h y hy ▸ hn x hx y hy hh,
      fun x hx y hy hh => h x hx ▸ h y hy ▸ he x hx y hy hh⟩
  · rintro ⟨hn, he⟩
    exact ⟨fun x hx y hy hh => (h x hx).symm ▸ (h y hy).symm ▸ hn x hx y hy hh,
      fun x hx y hy hh => (h x hx).symm ▸ (h y hy).symm ▸ he x hx y hy hh⟩

omit [Fintype V] [Finite Q] in
/-- Tests with the same live names and constraints have the same colour count. -/
theorem solution_congr {t u : NamedTest V} (hl : t.live = u.live)
    (h : ∀ f : V → Q, t.Satisfies f ↔ u.Satisfies f) :
    Nat.card (t.Solution b c) = Nat.card (u.Solution b c) := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro f
  unfold support
  rw [hl, h f]

private theorem solution_partition {t t₁ t₂ : NamedTest V} {p q : V}
    (h₁l : t₁.live = t.live) (h₂l : t₂.live = t.live)
    (h₁ : ∀ f : V → Q, t₁.Satisfies f ↔ t.Satisfies f ∧ f p = f q)
    (h₂ : ∀ f : V → Q, t₂.Satisfies f ↔ t.Satisfies f ∧ f p ≠ f q) :
    Nat.card (t.Solution b c) = Nat.card (t₁.Solution b c) + Nat.card (t₂.Solution b c) := by
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine (Equiv.sumCompl (fun f : t.Solution b c => f.val p = f.val q)).symm.trans ?_
  apply Equiv.sumCongr
  · refine ⟨fun f => ⟨f.val.val, (h₁ _).mpr ⟨f.val.property.1, f.property⟩,
        f.val.property.2.1, ?_⟩,
      fun f => ⟨⟨f.val, (h₁ _).mp f.property.1 |>.1, f.property.2.1, ?_⟩,
        (h₁ _).mp f.property.1 |>.2⟩, fun _ => rfl, fun _ => rfl⟩
    · simpa only [support, h₁l] using f.val.property.2.2
    · simpa only [support, h₁l] using f.property.2.2
  · refine ⟨fun f => ⟨f.val.val, (h₂ _).mpr ⟨f.val.property.1, f.property⟩,
        f.val.property.2.1, ?_⟩,
      fun f => ⟨⟨f.val, (h₂ _).mp f.property.1 |>.1, f.property.2.1, ?_⟩,
        (h₂ _).mp f.property.1 |>.2⟩, fun _ => rfl, fun _ => rfl⟩
    · simpa only [support, h₂l] using f.val.property.2.2
    · simpa only [support, h₂l] using f.property.2.2

/-- Split the extensions of a fixed rim colouring by equality at two live names. -/
theorem solution_split (t : NamedTest V) {p q : V} (hp : p ∈ t.live) (hq : q ∈ t.live) :
    Nat.card (t.Solution b c) = Nat.card ((t.event p {q} ∅).Solution b c) +
      Nat.card ((t.event p ∅ {q}).Solution b c) := by
  refine solution_partition b c rfl rfl (p := p) (q := q) ?_ ?_
  · intro f
    rw [t.satisfies_event hp (singleton_subset_iff.mpr hq) (empty_subset _) f]
    simp
  · intro f
    rw [t.satisfies_event hp (empty_subset _) (singleton_subset_iff.mpr hq) f]
    simp

omit [Fintype V] in
private theorem supports_insert {t u : NamedTest V} {v : V} (hl : t.live = insert v u.live) :
    t.support b = insert v (u.support b) := by simp only [support, hl, insert_union]

/-- Remove one nonrim name from the domain of a colouring, recording its colour separately. -/
private noncomputable def solutionInsertEquiv {t u : NamedTest V} {v : V} (P : (V → Q) → Q → Prop)
    (hl : t.live = insert v u.live) (hnew : v ∉ u.support b)
    (h : ∀ f : V → Q, t.Satisfies f ↔ u.Satisfies (Function.update f v default) ∧
      P (Function.update f v default) (f v)) :
    t.Solution b c ≃ {g : u.Solution b c × Q // P g.1.val g.2} where
  toFun f := by
    obtain ⟨hf, hp⟩ := (h f.val).mp f.property.1
    refine ⟨(⟨Function.update f.val v default, hf, ?_, ?_⟩, f.val v), hp⟩
    · intro i
      have hi : b i ≠ v := fun e => hnew (e ▸ u.rim_support b i)
      simpa only [Function.update_of_ne hi] using f.property.2.1 i
    · intro x hx
      by_cases he : x = v
      · simp [he]
      · rw [Function.update_of_ne he]
        apply f.property.2.2 x
        rw [supports_insert b hl]
        exact fun hx' => (mem_insert.mp hx').elim he hx
  invFun g := by
    have hz : Function.update (Function.update g.val.1.val v g.val.2) v default = g.val.1.val := by
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.mpr (g.val.1.property.2.2 v hnew).symm
    refine ⟨Function.update g.val.1.val v g.val.2, (h _).mpr ?_, ?_, ?_⟩
    · rw [hz, Function.update_self]
      exact ⟨g.val.1.property.1, g.property⟩
    · intro i
      have hi : b i ≠ v := fun e => hnew (e ▸ u.rim_support b i)
      simpa only [Function.update_of_ne hi] using g.val.1.property.2.1 i
    · intro x hx
      rw [supports_insert b hl] at hx
      have he : x ≠ v := fun e => hx (e ▸ mem_insert_self v (u.support b))
      rw [Function.update_of_ne he, g.val.1.property.2.2 x (fun hm => hx (mem_insert_of_mem hm))]
  left_inv f := by
    apply Subtype.ext
    change Function.update (Function.update f.val v default) v (f.val v) = f.val
    rw [Function.update_idem, Function.update_eq_self]
  right_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change Function.update (Function.update g.val.1.val v g.val.2) v default = g.val.1.val
      rw [Function.update_idem]
      exact Function.update_eq_self_iff.mpr (g.val.1.property.2.2 v hnew).symm
    · exact Function.update_self _ _ _

omit [Fintype V] [Finite Q] [Inhabited Q] in
private theorem star_satisfaction (t : NamedTest V) {v : V} {B : Finset V} (hB : B ⊆ t.live)
    (f : V → Q) : (t.star v B).Satisfies f ↔ t.Satisfies f ∧ ∀ p ∈ B, f v ≠ f p := by
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact fun x hx y hy h => hn x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) (Or.inl ⟨hx, hy, h⟩)
    · exact fun x hx y hy h => he x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) ⟨hx, hy, h⟩
    · exact fun p hp => hn v (mem_insert_self _ _) p (mem_insert_of_mem (hB hp)) (Or.inr (Or.inl ⟨rfl, hp⟩))
  · rintro ⟨⟨hn, he⟩, hs⟩
    constructor
    · intro x hx y hy h
      rcases h with ⟨hx', hy', h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hn x hx' y hy' h
      · exact hs y h
      · exact (hs x h).symm
    · intro x hx y hy ⟨hx', hy', h⟩
      exact he x hx' y hy' h

omit [Fintype V] [Finite Q] in
private noncomputable def starSolutionEquiv (t : NamedTest V) {v : V} {B : Finset V}
    (hnew : v ∉ t.support b) (hB : B ⊆ t.live) :
    (t.star v B).Solution b c ≃ {g : t.Solution b c × Q // ∀ p ∈ B, g.2 ≠ g.1.val p} := by
  refine solutionInsertEquiv b c (t := t.star v B) (fun f col => ∀ p ∈ B, col ≠ f p) rfl hnew ?_
  intro f
  have hsame (x : V) (hx : x ∈ t.live) : f x = Function.update f v default x :=
    have hvx : x ≠ v := fun e => hnew (e ▸ t.live_support b hx)
    (Function.update_of_ne hvx _ _).symm
  rw [star_satisfaction t hB, satisfies_congr_on hsame]
  refine and_congr_right fun _ => ?_
  exact forall₂_congr fun p hp => by rw [← hsame p (hB hp)]

omit [Fintype V] [Finite Q] in
/-- An isolated fresh interior name has one free choice from the palette. -/
theorem solution_empty_star (t : NamedTest V) {v : V} (hnew : v ∉ t.support b) :
    Nat.card ((t.star v ∅).Solution b c) = Nat.card Q * Nat.card (t.Solution b c) := by
  rw [Nat.card_congr (starSolutionEquiv b c t hnew (empty_subset _))]
  have e : {g : t.Solution b c × Q // ∀ p ∈ (∅ : Finset V), g.2 ≠ g.1.val p} ≃ t.Solution b c × Q :=
    ⟨Subtype.val, fun g => ⟨g, by simp⟩, fun g => Subtype.ext rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

/-- Adding a spoke deletes precisely the extensions in which its endpoint has the centre's
colour. Such extensions are pivot inequalities on the old test. -/
theorem solution_star_insert (t : NamedTest V) {v p : V} {B : Finset V}
    (hnew : v ∉ t.support b) (hp : p ∈ t.live) (hB : B ⊆ t.live) :
    Nat.card ((t.star v B).Solution b c) = Nat.card ((t.star v (insert p B)).Solution b c) +
      Nat.card ((t.event p ∅ B).Solution b c) := by
  rw [Nat.card_congr (starSolutionEquiv b c t hnew hB),
    Nat.card_congr (starSolutionEquiv b c t hnew (insert_subset_iff.mpr ⟨hp, hB⟩)), ← Nat.card_sum]
  apply Nat.card_congr
  let X := {g : t.Solution b c × Q // ∀ w ∈ B, g.2 ≠ g.1.val w}
  refine (Equiv.sumCompl (fun g : X => g.val.2 ≠ g.val.1.val p)).symm.trans (Equiv.sumCongr ?_ ?_)
  · exact ⟨fun g => ⟨g.val.val, (forall_mem_insert ..).mpr ⟨g.property, g.val.property⟩⟩,
      fun g => ⟨⟨g.val, ((forall_mem_insert ..).mp g.property).2⟩, ((forall_mem_insert ..).mp g.property).1⟩,
      fun _ => rfl, fun _ => rfl⟩
  · have hsat (f : V → Q) : (t.event p ∅ B).Satisfies f ↔ t.Satisfies f ∧
        ∀ w ∈ B, f p ≠ f w := by
      rw [t.satisfies_event hp (empty_subset _) hB]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g
      have he : g.val.val.2 = g.val.val.1.val p := not_not.mp g.property
      exact ⟨g.val.val.1.val, (hsat _).mpr ⟨g.val.val.1.property.1, he ▸ g.val.property⟩,
        g.val.val.1.property.2⟩
    · intro f
      have h := (hsat _).mp f.property.1
      exact ⟨⟨(⟨f.val, h.1, f.property.2⟩, f.val p), h.2⟩, not_not.mpr rfl⟩
    · intro g
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (Subtype.ext rfl) (not_not.mp g.property).symm
    · exact fun _ => rfl

omit [Fintype V] [Finite Q] in
/-- With the merged name's colour prescribed by equality, identification preserves the count. -/
theorem solution_identify (t : NamedTest V) {a p : V} (ha : a ∈ t.live) (hp : p ∈ t.live)
    (hap : a ≠ p) (hrim : a ∉ univ.image b) :
    Nat.card ((t.event p {a} ∅).Solution b c) = Nat.card ((t.identify a p).Solution b c) := by
  let u := t.identify a p
  let w := t.event p {a} ∅
  have hnew : a ∉ u.support b := by simp [u, support, hrim]
  have hl : w.live = insert a u.live := (insert_erase ha).symm
  have hs (f : V → Q) : w.Satisfies f ↔ u.Satisfies (Function.update f a default) ∧
      f a = Function.update f a default p := by
    rw [NamedTest.satisfies_event _ hp (singleton_subset_iff.mpr ha) (empty_subset _) f]
    simp only [mem_singleton, forall_eq, notMem_empty, false_implies, imp_true_iff, and_true,
      Function.update_of_ne hap.symm]
    rw [NamedTest.satisfies_identify _ hp hap]
    have hfill (hf : f p = f a) : Function.update f a default ∘ replace a p = f := by
      funext x
      by_cases hx : x = a
      · subst x; simpa [replace, Function.update_of_ne hap.symm] using hf
      · simp [replace, hx]
    constructor
    · rintro ⟨hf, he⟩
      refine ⟨?_, he.symm⟩
      rwa [hfill he]
    · rintro ⟨hf, he⟩
      exact ⟨hfill he.symm ▸ hf, he.symm⟩
  apply Nat.card_congr
  refine (solutionInsertEquiv b c (fun f q => q = f p) hl hnew hs).trans ?_
  exact ⟨fun x => x.val.1, fun f => ⟨(f, f.val p), rfl⟩,
    fun x => Subtype.ext (Prod.ext rfl x.property.symm), fun _ => rfl⟩

end FiveMinus.NamedTest
