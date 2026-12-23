module

public import FiveMinus.Four
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! Named equality and inequality tests for a rooted graph. Identities for their values express
splitting a colour constraint, adding a free colour, and identifying a pinned interior name. -/

namespace FiveMinus

open Finset
open scoped BigOperators

/-- Relations are imposed between live vertices only. An inequality loop is contradictory. -/
structure NamedTest (V : Type*) where
  live : Finset V
  apart : V → V → Prop
  equal : V → V → Prop

namespace NamedTest

variable {V : Type*} [DecidableEq V]

/-- The equality and inequality constraints met by an assignment of colours. -/
def Satisfies {A : Type*} (t : NamedTest V) (f : V → A) : Prop :=
  (∀ x ∈ t.live, ∀ y ∈ t.live, t.apart x y → f x ≠ f y) ∧
  (∀ x ∈ t.live, ∀ y ∈ t.live, t.equal x y → f x = f y)

/-- A simple graph on a specified set of its vertices, with no equality constraints. -/
def ofGraph (G : SimpleGraph V) (s : Finset V) : NamedTest V :=
  ⟨s, G.Adj, fun _ _ => False⟩

/-- Delete a name and all constraints incident to it. -/
def drop (t : NamedTest V) (v : V) : NamedTest V :=
  { t with live := t.live.erase v }

/-- Impose equalities and inequalities from one pivot to specified names. -/
def event (t : NamedTest V) (p : V) (E U : Finset V) : NamedTest V :=
  ⟨t.live, fun x y => t.apart x y ∨ x = p ∧ y ∈ U,
    fun x y => t.equal x y ∨ x = p ∧ y ∈ E⟩

/-- Add a centre to a test, with inequality spokes to the supplied names. -/
def star (t : NamedTest V) (v : V) (B : Finset V) : NamedTest V :=
  ⟨insert v t.live,
    fun x y => (x ∈ t.live ∧ y ∈ t.live ∧ t.apart x y) ∨
      (x = v ∧ y ∈ B) ∨ (y = v ∧ x ∈ B),
    fun x y => x ∈ t.live ∧ y ∈ t.live ∧ t.equal x y⟩

/-- Replace a name by the name with which it is identified. -/
def replace (removed keep x : V) : V := if x = removed then keep else x

/-- Identify two live names and retain `keep` as their representative. The original constraints
are pushed forward, including any resulting inequality loop. -/
def identify (t : NamedTest V) (removed keep : V) : NamedTest V :=
  ⟨t.live.erase removed,
    fun x y => ∃ a ∈ t.live, ∃ b ∈ t.live,
      replace removed keep a = x ∧ replace removed keep b = y ∧ t.apart a b,
    fun x y => ∃ a ∈ t.live, ∃ b ∈ t.live,
      replace removed keep a = x ∧ replace removed keep b = y ∧ t.equal a b⟩

@[simp] theorem live_drop (t : NamedTest V) (v : V) : (t.drop v).live = t.live.erase v := rfl
omit [DecidableEq V] in
@[simp] theorem live_event (t : NamedTest V) (p : V) (E U : Finset V) :
    (t.event p E U).live = t.live := rfl
@[simp] theorem live_star (t : NamedTest V) (v : V) (B : Finset V) :
    (t.star v B).live = insert v t.live := rfl
@[simp] theorem live_identify (t : NamedTest V) (a b : V) :
    (t.identify a b).live = t.live.erase a := rfl
@[simp] theorem apart_drop (t : NamedTest V) (v x y : V) :
    (t.drop v).apart x y ↔ t.apart x y := Iff.rfl
@[simp] theorem equal_drop (t : NamedTest V) (v x y : V) :
    (t.drop v).equal x y ↔ t.equal x y := Iff.rfl

/-- The current live neighbours of a name. -/
noncomputable def neighbors (t : NamedTest V) (v : V) : Finset V := by
  classical exact t.live.filter (t.apart v)

omit [DecidableEq V] in
@[simp] theorem mem_neighbors (t : NamedTest V) (v x : V) :
    x ∈ t.neighbors v ↔ x ∈ t.live ∧ t.apart v x := by
  classical simp [neighbors]

theorem neighbors_drop (t : NamedTest V) (x v : V) :
    (t.drop x).neighbors v = (t.neighbors v).erase x := by
  ext y
  simp only [mem_neighbors, live_drop, mem_erase, apart_drop]
  tauto

/-- At a name other than the two being identified, identification does not increase degree. -/
theorem neighbors_identify_card_le (t : NamedTest V) {a b v : V} (hvb : v ≠ b) :
    ((t.identify a b).neighbors v).card ≤ (t.neighbors v).card := by
  apply le_trans ?_ (Finset.card_image_le (f := replace a b) (s := t.neighbors v))
  apply Finset.card_le_card
  intro w hw
  obtain ⟨_, x, hx, y, hy, hxv, hwy, hadj⟩ := (mem_neighbors _ _ _).mp hw
  have hx' : x = v := by
    by_cases hxa : x = a
    · simp [replace, hxa, Ne.symm hvb] at hxv
    · simpa [replace, hxa] using hxv
  subst x
  exact Finset.mem_image.mpr ⟨y, (mem_neighbors _ _ _).mpr ⟨hy, hadj⟩, hwy⟩

/-- Identifying two distinct neighbours replaces them by at most one neighbour. -/
theorem neighbors_identify_card_lt (t : NamedTest V) {a b v : V}
    (ha : a ∈ t.neighbors v) (hb : b ∈ t.neighbors v) (hvb : v ≠ b) :
    ((t.identify a b).neighbors v).card < (t.neighbors v).card := by
  have hsub : (t.identify a b).neighbors v ⊆ (t.neighbors v).erase a := by
    intro w hw
    obtain ⟨hwmem, x, hx, y, hy, hxv, hwy, hadj⟩ := (mem_neighbors _ _ _).mp hw
    have hx' : x = v := by
      by_cases hxa : x = a
      · simp [replace, hxa, Ne.symm hvb] at hxv
      · simpa [replace, hxa] using hxv
    subst x
    refine mem_erase.mpr ⟨(mem_erase.mp hwmem).1, ?_⟩
    by_cases hya : y = a
    · have hbw : b = w := by simpa [replace, hya] using hwy
      exact hbw ▸ hb
    · have hyw : y = w := by simpa [replace, hya] using hwy
      exact hyw ▸ (mem_neighbors _ _ _).mpr ⟨hy, hadj⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha)

/-- The centre of a loopless inequality star may be reconstructed after deleting it. -/
theorem satisfies_drop_star (t : NamedTest V) {v : V} (hv : v ∈ t.live)
    (hsym : ∀ ⦃x y⦄, t.apart x y → t.apart y x)
    (hequal : ∀ x, ¬ t.equal v x ∧ ¬ t.equal x v) {A : Type*} (f : V → A) :
    (t.drop v |>.star v (t.neighbors v)).Satisfies f ↔ t.Satisfies f := by
  have hl : (t.drop v |>.star v (t.neighbors v)).live = t.live := by simp [hv]
  simp only [Satisfies, hl]
  constructor
  · rintro ⟨ha, he⟩
    constructor
    · intro x hx y hy hxy
      apply ha x hx y hy
      change (_ ∧ _ ∧ t.apart x y) ∨ (x = v ∧ y ∈ t.neighbors v) ∨
        (y = v ∧ x ∈ t.neighbors v)
      by_cases hxv : x = v
      · subst x
        exact Or.inr (Or.inl ⟨rfl, (mem_neighbors _ _ _).mpr ⟨hy, hxy⟩⟩)
      by_cases hyv : y = v
      · subst y
        exact Or.inr (Or.inr ⟨rfl, (mem_neighbors _ _ _).mpr ⟨hx, hsym hxy⟩⟩)
      exact Or.inl ⟨mem_erase.mpr ⟨hxv, hx⟩, mem_erase.mpr ⟨hyv, hy⟩, hxy⟩
    · intro x hx y hy hxy
      have hxv : x ≠ v := fun h => (hequal y).1 (h ▸ hxy)
      have hyv : y ≠ v := fun h => (hequal x).2 (h ▸ hxy)
      exact he x hx y hy ⟨mem_erase.mpr ⟨hxv, hx⟩, mem_erase.mpr ⟨hyv, hy⟩, hxy⟩
  · rintro ⟨ha, he⟩
    constructor
    · intro x hx y hy hxy
      rcases hxy with ⟨_, _, hxy⟩ | ⟨rfl, hyv⟩ | ⟨rfl, hxv⟩
      · exact ha x hx y hy hxy
      · exact ha _ hx y hy (mem_neighbors _ _ _ |>.mp hyv).2
      · exact (ha _ hy x hx (mem_neighbors _ _ _ |>.mp hxv).2).symm
    · intro x hx y hy hxy
      exact he x hx y hy hxy.2.2

omit [DecidableEq V] in
/-- Satisfaction of a test augmented by constraints at a live pivot. -/
theorem satisfies_event {A : Type*} (t : NamedTest V) {p : V} {E U : Finset V}
    (hp : p ∈ t.live) (hE : E ⊆ t.live) (hU : U ⊆ t.live) (f : V → A) :
    (t.event p E U).Satisfies f ↔
      t.Satisfies f ∧ (∀ q ∈ E, f p = f q) ∧ (∀ q ∈ U, f p ≠ f q) := by
  constructor
  · rintro ⟨hne, heq⟩
    exact ⟨⟨fun a ha b hb h => hne a ha b hb (Or.inl h),
      fun a ha b hb h => heq a ha b hb (Or.inl h)⟩,
      fun q hq => heq p hp q (hE hq) (Or.inr ⟨rfl, hq⟩),
      fun q hq => hne p hp q (hU hq) (Or.inr ⟨rfl, hq⟩)⟩
  · rintro ⟨⟨hne, heq⟩, hE', hU'⟩
    exact ⟨fun a ha b hb h => h.elim (hne a ha b hb)
      (fun ⟨hap, h⟩ => hap.symm ▸ hU' b h),
      fun a ha b hb h => h.elim (heq a ha b hb)
      (fun ⟨hap, h⟩ => hap.symm ▸ hE' b h)⟩

/-- A replaced name has the same underlying constraints as the original assignment with the
retained name's colour at the removed name. -/
theorem satisfies_identify {A : Type*} (t : NamedTest V) {a b : V}
    (hb : b ∈ t.live) (hab : a ≠ b) (f : V → A) :
    (t.identify a b).Satisfies f ↔ t.Satisfies (f ∘ replace a b) := by
  have hrep {x : V} (hx : x ∈ t.live) : replace a b x ∈ (t.identify a b).live := by
    by_cases h : x = a
    · exact mem_erase.mpr ⟨by simpa [replace, h] using hab.symm, by simpa [replace, h] using hb⟩
    · exact mem_erase.mpr ⟨by simp [replace, h], by simpa [replace, h] using hx⟩
  constructor
  · rintro ⟨hn, he⟩
    exact ⟨fun x hx y hy h => hn _ (hrep hx) _ (hrep hy) ⟨x, hx, y, hy, rfl, rfl, h⟩,
      fun x hx y hy h => he _ (hrep hx) _ (hrep hy) ⟨x, hx, y, hy, rfl, rfl, h⟩⟩
  · rintro ⟨hn, he⟩
    constructor
    · intro x hx y hy ⟨x', hx', y', hy', ha, hb, h⟩
      simpa only [Function.comp_apply, ha, hb] using hn x' hx' y' hy' h
    · intro x hx y hy ⟨x', hx', y', hy', ha, hb, h⟩
      simpa only [Function.comp_apply, ha, hb] using he x' hx' y' hy' h

/-- Deleting a third name commutes with identification on assignments to live names. -/
theorem satisfies_identify_drop {A : Type*} (t : NamedTest V) {a b v : V}
    (hva : v ≠ a) (f : V → A) :
    ((t.identify a b).drop v).Satisfies f ↔ ((t.drop v).identify a b).Satisfies f := by
  have hl : ((t.identify a b).drop v).live = ((t.drop v).identify a b).live :=
    by ext x; simp only [live_drop, live_identify, mem_erase]; tauto
  have hpreimage {x y : V} (h : replace a b x = y) (hy : y ≠ v) : x ≠ v := by
    rintro rfl
    exact hy (by simpa [replace, hva] using h.symm)
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      rintro ⟨x', hx', y', hy', rfl, rfl, h⟩
      exact hn _ (hl ▸ hx) _ (hl ▸ hy) ⟨x', (mem_erase.mp hx').2, y', (mem_erase.mp hy').2, rfl, rfl, h⟩
    · intro x hx y hy
      rintro ⟨x', hx', y', hy', rfl, rfl, h⟩
      exact he _ (hl ▸ hx) _ (hl ▸ hy) ⟨x', (mem_erase.mp hx').2, y', (mem_erase.mp hy').2, rfl, rfl, h⟩
  · rintro ⟨hn, he⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      rintro ⟨x', hx', y', hy', hxq, hyq, h⟩
      exact hn _ (hl ▸ hx) _ (hl ▸ hy) ⟨x', mem_erase.mpr ⟨hpreimage hxq (mem_erase.mp hx).1, hx'⟩,
        y', mem_erase.mpr ⟨hpreimage hyq (mem_erase.mp hy).1, hy'⟩, hxq, hyq, h⟩
    · intro x hx y hy
      rintro ⟨x', hx', y', hy', hxq, hyq, h⟩
      exact he _ (hl ▸ hx) _ (hl ▸ hy) ⟨x', mem_erase.mpr ⟨hpreimage hxq (mem_erase.mp hx).1, hx'⟩,
        y', mem_erase.mpr ⟨hpreimage hyq (mem_erase.mp hy).1, hy'⟩, hxq, hyq, h⟩

/-- Merging a fresh star centre into a live attachment turns the spokes to inequalities at
that attachment. -/
theorem satisfies_star_identify {A : Type*} (t : NamedTest V) {v p : V} {B : Finset V}
    (hv : v ∉ t.live) (hp : p ∈ t.live) (hB : B ⊆ t.live) (f : V → A) :
    ((t.star v B).identify v p).Satisfies f ↔ (t.event p ∅ B).Satisfies f := by
  have hvp : v ≠ p := fun e => hv (e ▸ hp)
  rw [satisfies_identify _ (mem_insert_of_mem hp) hvp]
  rw [satisfies_event _ hp (empty_subset _) hB]
  have hfix {x : V} (hx : x ∈ t.live) : replace v p x = x := by
    have h : x ≠ v := fun h => hv (h ▸ hx)
    simp [replace, h]
  have hreplace : replace v p v = p := by simp [replace]
  simp only [notMem_empty, false_implies, imp_true_iff, true_and]
  constructor
  · rintro ⟨hn, he⟩
    constructor
    · constructor
      · intro x hx y hy h
        simpa only [Function.comp_apply, hfix hx, hfix hy] using
          hn x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) (Or.inl ⟨hx, hy, h⟩)
      · intro x hx y hy h
        simpa only [Function.comp_apply, hfix hx, hfix hy] using
          he x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) ⟨hx, hy, h⟩
    · intro q hq
      simpa only [Function.comp_apply, hreplace, hfix (hB hq)] using
        hn v (mem_insert_self _ _) q (mem_insert_of_mem (hB hq)) (Or.inr (Or.inl ⟨rfl, hq⟩))
  · rintro ⟨⟨hn, he⟩, hi⟩
    constructor
    · intro x hx y hy h
      rcases h with ⟨hx', hy', h⟩ | ⟨rfl, hy'⟩ | ⟨rfl, hx'⟩
      · simpa only [Function.comp_apply, hfix hx', hfix hy'] using hn x hx' y hy' h
      · simpa only [Function.comp_apply, hreplace, hfix (hB hy')] using hi y hy'
      · simpa only [Function.comp_apply, hreplace, hfix (hB hx')] using (hi x hx').symm
    · intro x hx y hy ⟨hx', hy', h⟩
      simpa only [Function.comp_apply, hfix hx', hfix hy'] using he x hx' y hy' h


end NamedTest

/-- Value operations on named tests at five. `admissible` marks the smaller planar tests on
which the critical witness is nonnegative. The value identities follow from splitting colour
assignments and hence hold for the formal boundary evaluation. -/
structure StarEvaluation (V : Type*) [DecidableEq V] where
  rim : Finset V
  value : NamedTest V → ℝ
  admissible : NamedTest V → Prop
  nonneg : ∀ {t}, admissible t → 0 ≤ value t
  congr : ∀ {t s}, t.live = s.live →
    (∀ (f : V → ℕ), t.Satisfies f ↔ s.Satisfies f) → value t = value s
  split : ∀ (t : NamedTest V) {p q}, p ∈ t.live → q ∈ t.live →
    value t = value (t.event p {q} ∅) + value (t.event p ∅ {q})
  empty_star : ∀ (t : NamedTest V) {v}, v ∉ t.live → v ∉ rim →
    value (t.star v ∅) = 5 * value t
  star_insert : ∀ (t : NamedTest V) {v p B}, v ∉ t.live → v ∉ rim →
    p ∈ t.live → B ⊆ t.live → p ∉ B →
    value (t.star v B) = value (t.star v (insert p B)) + value (t.event p ∅ B)
  identify : ∀ (t : NamedTest V) {a b}, a ∈ t.live → b ∈ t.live → a ≠ b → a ∉ rim →
    value (t.event b {a} ∅) = value (t.identify a b)

namespace StarEvaluation

variable {V : Type*} [DecidableEq V] (L : StarEvaluation V)

/-- Every first-repetition test at this centre is admissible. -/
def CanRepeat (t : NamedTest V) (v : V) : Prop :=
  ∀ p ∈ t.neighbors v, ∀ E U, E ⊆ t.neighbors v → U ⊆ t.neighbors v →
    L.admissible ((t.drop v).event p E U)

/-- Split an existing pivot event according to the colour at another live name. -/
theorem event_split (t : NamedTest V) {p q : V} {E U : Finset V}
    (hp : p ∈ t.live) (hq : q ∈ t.live) (hE : E ⊆ t.live) (hU : U ⊆ t.live) :
    L.value (t.event p E U) = L.value (t.event p (insert q E) U) +
      L.value (t.event p E (insert q U)) := by
  rw [L.split (t.event p E U) hp hq]
  congr 1
  · apply L.congr (by simp)
    intro f
    rw [NamedTest.satisfies_event (t.event p E U) hp (singleton_subset_iff.mpr hq) (empty_subset _) f]
    rw [NamedTest.satisfies_event _ hp hE hU f]
    rw [NamedTest.satisfies_event _ hp (insert_subset_iff.mpr ⟨hq, hE⟩) hU f]
    simp only [forall_mem_insert, mem_singleton, forall_eq, notMem_empty, false_implies,
      imp_true_iff, and_true]
    tauto
  · apply L.congr (by simp)
    intro f
    rw [NamedTest.satisfies_event (t.event p E U) hp (empty_subset _) (singleton_subset_iff.mpr hq) f]
    rw [NamedTest.satisfies_event _ hp hE hU f]
    rw [NamedTest.satisfies_event _ hp hE (insert_subset_iff.mpr ⟨hq, hU⟩) f]
    simp only [forall_mem_insert, mem_singleton, forall_eq, notMem_empty, false_implies,
      imp_true_iff, true_and]
    tauto

theorem event_empty (t : NamedTest V) {p : V} (hp : p ∈ t.live) :
    L.value (t.event p ∅ ∅) = L.value t := by
  apply L.congr (by simp)
  intro f
  simp [NamedTest.satisfies_event _ hp (empty_subset _) (empty_subset _) f]

theorem event_equal_symm (t : NamedTest V) {p q : V} (hp : p ∈ t.live) (hq : q ∈ t.live) :
    L.value (t.event p {q} ∅) = L.value (t.event q {p} ∅) := by
  apply L.congr (by simp)
  intro f
  rw [NamedTest.satisfies_event _ hp (singleton_subset_iff.mpr hq) (empty_subset _) f,
    NamedTest.satisfies_event _ hq (singleton_subset_iff.mpr hp) (empty_subset _) f]
  simp [eq_comm]

private theorem neighbors_subset_drop {t : NamedTest V} {v : V} (hloop : ¬ t.apart v v) :
    t.neighbors v ⊆ (t.drop v).live := by
  intro x hx
  obtain ⟨hmem, ha⟩ := (NamedTest.mem_neighbors _ _ _).mp hx
  exact mem_erase.mpr ⟨fun h => hloop (h ▸ ha), hmem⟩

private theorem inequality_event_le {t : NamedTest V} {v p : V}
    (hloop : ¬ t.apart v v) (hrep : L.CanRepeat t v) (hp : p ∈ t.neighbors v)
    {U : Finset V} (hU : U ⊆ t.neighbors v) :
    L.value ((t.drop v).event p ∅ U) ≤ L.value (t.drop v) := by
  have hsub := neighbors_subset_drop hloop
  induction U using Finset.induction_on with
  | empty => rw [L.event_empty _ (hsub hp)]
  | @insert q U hq ih =>
    obtain ⟨hqn, hUn⟩ := insert_subset_iff.mp hU
    have hs := L.event_split (t.drop v) (hsub hp) (hsub hqn) (empty_subset _) (hUn.trans hsub)
    rw [insert_empty_eq] at hs
    have hn := L.nonneg (hrep p hp {q} U (singleton_subset_iff.mpr hqn) hUn)
    linarith only [hs, hn, ih hUn]

private theorem star_bound_of_subset {t : NamedTest V} {v : V}
    (hinterior : v ∉ L.rim) (hloop : ¬ t.apart v v) (hrep : L.CanRepeat t v)
    {A B : Finset V} (hAB : A ⊆ B) (hB : B ⊆ t.neighbors v) :
    L.value ((t.drop v).star v A) ≤ L.value ((t.drop v).star v B) +
      ((B.card : ℝ) - (A.card : ℝ)) * L.value (t.drop v) := by
  have hsub := neighbors_subset_drop hloop
  have hv : v ∉ (t.drop v).live := notMem_erase _ _
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : A = B
    · simp [he]
    obtain ⟨p, hpB, hpA⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, he⟩)
    have hAp : A ⊆ B.erase p := fun x hx =>
      mem_erase.mpr ⟨fun h => hpA (h ▸ hx), hAB hx⟩
    have hBn : B.erase p ⊆ t.neighbors v := (erase_subset _ _).trans hB
    have hs := L.star_insert (t.drop v) hv hinterior (hsub (hB hpB)) (hBn.trans hsub)
        (notMem_erase _ _)
    rw [insert_erase hpB] at hs
    have hcost := L.inequality_event_le hloop hrep (hB hpB) hBn
    have hc : (B.card : ℝ) = ((B.erase p).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hpB).symm
    rw [hc]
    linarith only [ih _ (erase_ssubset hpB) hAp hBn, hs, hcost]

/-- The first-repetition lower bound at an interior centre. -/
theorem first_repetition {t : NamedTest V} {v : V} (hv : v ∈ t.live)
    (hinterior : v ∉ L.rim) (hsym : ∀ ⦃x y⦄, t.apart x y → t.apart y x)
    (hloop : ¬ t.apart v v) (hequal : ∀ x, ¬ t.equal v x ∧ ¬ t.equal x v)
    (hrep : L.CanRepeat t v) :
    (5 - ((t.neighbors v).card : ℝ)) * L.value (t.drop v) ≤ L.value t := by
  have hs := L.star_bound_of_subset hinterior hloop hrep
    (A := ∅) (B := t.neighbors v) (empty_subset _) (Subset.rfl)
  rw [L.empty_star _ (notMem_erase _ _) hinterior] at hs
  have heq : L.value ((t.drop v).star v (t.neighbors v)) = L.value t :=
    L.congr (by simp [hv]) (t.satisfies_drop_star hv hsym hequal)
  rw [heq, card_empty, Nat.cast_zero, sub_zero] at hs
  linarith only [hs]

/-- Start the first-repetition expansion with a prescribed pair. Its equality contributes an
additional term to the lower bound. -/
theorem first_repetition_pair {t : NamedTest V} {v p q : V} (hv : v ∈ t.live)
    (hinterior : v ∉ L.rim) (hsym : ∀ ⦃x y⦄, t.apart x y → t.apart y x)
    (hloop : ¬ t.apart v v) (hequal : ∀ x, ¬ t.equal v x ∧ ¬ t.equal x v)
    (hrep : L.CanRepeat t v) (hp : p ∈ t.neighbors v) (hq : q ∈ t.neighbors v) (hpq : p ≠ q) :
    (5 - ((t.neighbors v).card : ℝ)) * L.value (t.drop v) +
      L.value ((t.drop v).event p {q} ∅) ≤ L.value t := by
  have hsub := neighbors_subset_drop hloop
  have hp' := hsub hp
  have hq' := hsub hq
  have hv' : v ∉ (t.drop v).live := notMem_erase _ _
  have he := L.empty_star (t.drop v) hv' hinterior
  have hqstar := L.star_insert (t.drop v) hv' hinterior hq' (empty_subset _) (notMem_empty _)
  have hpstar := L.star_insert (t.drop v) hv' hinterior hp' (singleton_subset_iff.mpr hq')
    (notMem_singleton.mpr hpq)
  have hsplit := L.event_split (t.drop v) hp' hq' (empty_subset _) (empty_subset _)
  simp only [insert_empty_eq, L.event_empty _ hp', L.event_empty _ hq'] at hqstar hsplit
  have hb := L.star_bound_of_subset hinterior hloop hrep (A := {p, q}) (B := t.neighbors v)
    (insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr hq⟩) (Subset.rfl)
  have hcard : ({p, q} : Finset V).card = 2 := by simp [hpq]
  have heq : L.value ((t.drop v).star v (t.neighbors v)) = L.value t :=
    L.congr (by simp [hv]) (t.satisfies_drop_star hv hsym hequal)
  rw [heq, hcard, Nat.cast_ofNat] at hb
  linarith only [he, hqstar, hpstar, hsplit, hb]

/-- At a zero-valued centre of degree at most four, deletion also has value zero if the
resulting test is admissible. -/
theorem drop_of_zero {t : NamedTest V} {v : V} (hv : v ∈ t.live)
    (hinterior : v ∉ L.rim) (hsym : ∀ ⦃x y⦄, t.apart x y → t.apart y x)
    (hloop : ¬ t.apart v v) (hequal : ∀ x, ¬ t.equal v x ∧ ¬ t.equal x v)
    (hrep : L.CanRepeat t v) (hdegree : (t.neighbors v).card < 5)
    (hdrop : L.admissible (t.drop v)) (hzero : L.value t = 0) : L.value (t.drop v) = 0 := by
  have h := L.first_repetition hv hinterior hsym hloop hequal hrep
  rw [hzero] at h
  have hc : 0 < 5 - ((t.neighbors v).card : ℝ) := sub_pos.mpr (by exact_mod_cast hdegree)
  exact le_antisymm (nonpos_of_mul_nonpos_right h hc) (L.nonneg hdrop)

/-- At a zero-valued degree-five centre, any pair can be identified after deletion. -/
theorem pair_of_zero {t : NamedTest V} {v p q : V} (hv : v ∈ t.live)
    (hinterior : v ∉ L.rim) (hsym : ∀ ⦃x y⦄, t.apart x y → t.apart y x)
    (hloop : ¬ t.apart v v) (hequal : ∀ x, ¬ t.equal v x ∧ ¬ t.equal x v)
    (hrep : L.CanRepeat t v) (hp : p ∈ t.neighbors v) (hq : q ∈ t.neighbors v) (hpq : p ≠ q)
    (hdegree : (t.neighbors v).card = 5) (hzero : L.value t = 0) :
    L.value ((t.drop v).event p {q} ∅) = 0 := by
  have h := L.first_repetition_pair hv hinterior hsym hloop hequal hrep hp hq hpq
  rw [hzero, hdegree] at h
  have hn := L.nonneg (hrep p hp {q} ∅ (singleton_subset_iff.mpr hq) (empty_subset _))
  norm_num at h
  exact le_antisymm h hn

/-- A rooted critical graph has minimum interior degree five. The first-repetition tests at
the vertex must be admissible, and the deletion must be a proper rooted subgraph of positive
value. -/
theorem interior_degree_ge_five {G : SimpleGraph V} {s : Finset V} {v : V}
    (hv : v ∈ s) (hinterior : v ∉ L.rim) (hrep : L.CanRepeat (NamedTest.ofGraph G s) v)
    (hzero : L.value (NamedTest.ofGraph G s) = 0)
    (hpositive : 0 < L.value ((NamedTest.ofGraph G s).drop v)) :
    5 ≤ ((NamedTest.ofGraph G s).neighbors v).card := by
  by_contra! hdegree
  have h := L.first_repetition (t := NamedTest.ofGraph G s) hv hinterior
    (fun _ _ e => SimpleGraph.Adj.symm e) G.irrefl (fun _ => ⟨id, id⟩) hrep
  rw [hzero] at h
  have hc : 0 < 5 - (((NamedTest.ofGraph G s).neighbors v).card : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hdegree)
  exact not_lt_of_ge h (mul_pos hc hpositive)

/-- The part of criticality used for vertex deletions. Every proper induced subgraph retaining
all rim vertices has positive value. -/
structure RootedCritical (L : StarEvaluation V) (G : SimpleGraph V) (s : Finset V) : Prop where
  rim_live : L.rim ⊆ s
  zero : L.value (NamedTest.ofGraph G s) = 0
  deletion_pos : ∀ {r}, r ⊂ s → L.rim ⊆ r → 0 < L.value (NamedTest.ofGraph G r)

theorem RootedCritical.degree_ge_five {L : StarEvaluation V} {G : SimpleGraph V} {s : Finset V}
    (h : L.RootedCritical G s) {v : V} (hv : v ∈ s) (hint : v ∉ L.rim)
    (hrep : L.CanRepeat (NamedTest.ofGraph G s) v) :
    5 ≤ ((NamedTest.ofGraph G s).neighbors v).card := by
  refine L.interior_degree_ge_five hv hint hrep h.zero (h.deletion_pos (erase_ssubset hv) ?_)
  intro x hx
  exact mem_erase.mpr ⟨fun e => hint (e ▸ hx), h.rim_live hx⟩

end StarEvaluation
end FiveMinus
