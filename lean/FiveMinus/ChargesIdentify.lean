module

public import FiveMinus.ChargesCritical
public import FiveMinus.Star

@[expose] public section

/-! The zero-valued graph obtained by identification, and the degree
restrictions inherited by its inclusion-minimal zero subgraph. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped Classical

variable {V : Type*}

/-- A graph on named vertices, including its specified live isolated vertices. -/
structure SupportedGraph (V : Type*) where
  live : Finset V
  graph : SimpleGraph V
  supported : ∀ {x y}, graph.Adj x y → x ∈ live

namespace SupportedGraph

variable (P : SupportedGraph V)

def test : NamedTest V := NamedTest.ofGraph P.graph P.live

def Below (P Q : SupportedGraph V) : Prop := P.live ⊆ Q.live ∧ P.graph ≤ Q.graph

def Proper (P Q : SupportedGraph V) : Prop :=
  P.Below Q ∧ (P.live ≠ Q.live ∨ P.graph ≠ Q.graph)

theorem below_refl : P.Below P := ⟨Finset.Subset.rfl, le_rfl⟩

theorem Below.trans {P Q R : SupportedGraph V} (h : P.Below Q) (h' : Q.Below R) : P.Below R :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem neighbors_mono {P Q : SupportedGraph V} (h : P.Below Q) (v : V) :
    P.test.neighbors v ⊆ Q.test.neighbors v := by
  intro y hy
  obtain ⟨hy, hadj⟩ := (NamedTest.mem_neighbors _ _ _).mp hy
  exact (NamedTest.mem_neighbors _ _ _).mpr ⟨h.1 hy, h.2 hadj⟩

variable [Fintype V]

def size : ℕ := P.live.card + P.graph.edgeFinset.card

theorem proper_size {P Q : SupportedGraph V} (h : P.Proper Q) : P.size < Q.size := by
  have hl : P.live.card ≤ Q.live.card := Finset.card_le_card h.1.1
  have he : P.graph.edgeFinset ⊆ Q.graph.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono h.1.2 (SimpleGraph.mem_edgeFinset.mp he))
  have hc := Finset.card_le_card he
  rcases h.2 with hl' | he'
  · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.1.1, hl'⟩)
    unfold size
    omega
  · have hneq : P.graph.edgeFinset ≠ Q.graph.edgeFinset := fun h =>
      he' (SimpleGraph.edgeFinset_inj.mp h)
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨he, hneq⟩)
    unfold size
    omega

variable [DecidableEq V] in
/-- An inclusion-minimal zero graph above the fixed rim, with positivity
of all smaller retained graphs. -/
structure MinimalZero (L : StarEvaluation V) (rim P : SupportedGraph V) : Prop where
  rimBelow : rim.Below P
  zero : L.value P.test = 0
  positive : ∀ Q, rim.Below Q → Q.Proper P → 0 < L.value Q.test

theorem extract_zero (L : StarEvaluation V) (rim P : SupportedGraph V) (incl : rim.Below P)
    (zero : L.value P.test = 0)
    (nonnegative : ∀ Q, rim.Below Q → Q.Below P → 0 ≤ L.value Q.test) :
    ∃ H, H.Below P ∧ MinimalZero L rim H := by
  let candidates : Set (SupportedGraph V) :=
    {H | rim.Below H ∧ H.Below P ∧ L.value H.test = 0}
  obtain ⟨H, hH, hmin⟩ :=
    (measure (fun H : SupportedGraph V => H.size)).wf.has_min candidates ⟨P, incl, P.below_refl, zero⟩
  refine ⟨H, hH.2.1, hH.1, hH.2.2, ?_⟩
  intro Q hr hQ
  have hb := hQ.1.trans hH.2.1
  have hn := nonnegative Q hr hb
  by_contra! hnp
  exact hmin Q ⟨hr, hb, le_antisymm hnp hn⟩ (proper_size hQ)

variable {P}

def dropVertex (P : SupportedGraph V) (v : V) : SupportedGraph V where
  live := P.live.erase v
  graph := {
    Adj x y := x ≠ v ∧ y ≠ v ∧ P.graph.Adj x y
    symm := ⟨by rintro x y ⟨hx, hy, hxy⟩; exact ⟨hy, hx, hxy.symm⟩⟩
    loopless := ⟨fun _ h => P.graph.irrefl h.2.2⟩ }
  supported := fun h => Finset.mem_erase.mpr ⟨h.1, P.supported h.2.2⟩

omit [Fintype V] in
theorem dropVertex_test (L : StarEvaluation V) (P : SupportedGraph V) (v : V) :
    L.value (P.dropVertex v).test = L.value (P.test.drop v) := by
  apply L.congr (t := (P.dropVertex v).test) (s := P.test.drop v) rfl
  intro f
  simp only [NamedTest.Satisfies, test, NamedTest.ofGraph, dropVertex, NamedTest.drop]
  constructor
  · intro hp
    exact ⟨fun x hx y hy hxy => hp.1 x hx y hy
      ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1, hxy⟩, hp.2⟩
  · intro hp
    exact ⟨fun x hx y hy hxy => hp.1 x hx y hy hxy.2.2, hp.2⟩

theorem MinimalZero.degree_ge_five {L : StarEvaluation V} {rim H : SupportedGraph V}
    (h : MinimalZero L rim H) (rimLive : rim.live = L.rim) {v : V}
    (hv : v ∈ H.live) (hi : v ∉ L.rim) (rep : L.CanRepeat H.test v) :
    5 ≤ (H.test.neighbors v).card := by
  apply L.interior_degree_ge_five hv hi rep h.zero
  change 0 < L.value (H.test.drop v)
  rw [← H.dropVertex_test L v]
  have hvel : v ∉ rim.live := by simpa only [rimLive] using hi
  have hr : rim.Below (H.dropVertex v) := by
    constructor
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun he => hvel (he ▸ hx), h.rimBelow.1 hx⟩
    · intro x y he
      exact ⟨fun hx => hvel (hx ▸ rim.supported he),
        fun hy => hvel (hy ▸ rim.supported he.symm), h.rimBelow.2 he⟩
  apply h.positive _ hr
  exact ⟨⟨Finset.erase_subset _ _, fun _ _ he => he.2.2⟩,
    Or.inl (ne_of_lt (Finset.erase_ssubset hv))⟩

/-- Identification after deleting the centre. Adjacency is exactly the
merged inequality relation, with inequality loops dropped. The hypothesis of
nonadjacent flanks ensures no such loop occurs in the test. -/
def merge (P : SupportedGraph V) (v a b : V) : SupportedGraph V where
  live := ((P.test.drop v).identify a b).live
  graph := {
    Adj x y := x ≠ y ∧ x ∈ ((P.test.drop v).identify a b).live ∧
      y ∈ ((P.test.drop v).identify a b).live ∧ ((P.test.drop v).identify a b).apart x y
    symm := ⟨by
      rintro x y ⟨hne, hx, hy, x', hx', y', hy', ex, ey, hadj⟩
      exact ⟨hne.symm, hy, hx, y', hy', x', hx', ey, ex, hadj.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  supported := fun h => h.2.1

omit [Fintype V] in
theorem merge_apart_irrefl {v a b : V} (hne : ¬ P.graph.Adj a b) (x : V) :
    ¬ ((P.test.drop v).identify a b).apart x x := by
  rintro ⟨x', _, y', _, hxa, hya, hxy⟩
  have h := hxa.trans hya.symm
  by_cases hx : x' = a <;> by_cases hy : y' = a
  · subst x' y'
    exact P.graph.irrefl hxy
  · subst x'
    have h' : b = y' := by simpa [NamedTest.replace, hy] using h
    exact hne (h'.symm ▸ hxy)
  · subst y'
    have h' : x' = b := by simpa [NamedTest.replace, hx] using h
    exact hne (h' ▸ hxy).symm
  · have h' : x' = y' := by simpa [NamedTest.replace, hx, hy] using h
    exact P.graph.irrefl (h' ▸ hxy)

omit [Fintype V] in
theorem merge_test (L : StarEvaluation V) {v a b : V} (hab : ¬ P.graph.Adj a b) :
    L.value (P.merge v a b).test = L.value ((P.test.drop v).identify a b) := by
  apply L.congr (t := (P.merge v a b).test) (s := (P.test.drop v).identify a b) rfl
  intro f
  constructor
  · intro h
    constructor
    · intro x hx y hy hadj
      exact h.1 x hx y hy ⟨fun he => P.merge_apart_irrefl hab x (he.symm ▸ hadj), hx, hy, hadj⟩
    · rintro x _ y _ ⟨u, _, z, _, _, _, huz⟩
      exact huz.elim
  · intro h
    exact ⟨fun x hx y hy hadj => h.1 x hx y hy hadj.2.2.2, fun _ _ _ _ h => h.elim⟩

omit [Fintype V] in
theorem merge_zero (L : StarEvaluation V) {v a b : V}
    (hv : v ∈ P.live) (hi : v ∉ L.rim) (ha : a ∉ L.rim) (ab : a ≠ b)
    (h₁ : a ∈ P.test.neighbors v) (h₂ : b ∈ P.test.neighbors v)
    (hd : (P.test.neighbors v).card = 5) (nonadj : ¬ P.graph.Adj a b)
    (repeatable : L.CanRepeat P.test v) (zero : L.value P.test = 0) :
    L.value (P.merge v a b).test = 0 := by
  have hzero := L.pair_of_zero (t := P.test) hv hi (fun _ _ h => SimpleGraph.Adj.symm h) P.graph.irrefl
    (fun _ => ⟨id, id⟩) repeatable h₂ h₁ ab.symm hd zero
  have ha' := (NamedTest.mem_neighbors _ _ _).mp h₁
  have hb' := (NamedTest.mem_neighbors _ _ _).mp h₂
  have has : a ∈ (P.test.drop v).live :=
    Finset.mem_erase.mpr ⟨fun h => P.graph.irrefl (h ▸ ha'.2), ha'.1⟩
  have hbs : b ∈ (P.test.drop v).live :=
    Finset.mem_erase.mpr ⟨fun h => P.graph.irrefl (h ▸ hb'.2), hb'.1⟩
  rw [P.merge_test L nonadj, ← L.identify _ has hbs ab ha]
  exact hzero

omit [Fintype V] in
theorem merge_neighbors_subset {v a b x : V} :
    (P.merge v a b).test.neighbors x ⊆ ((P.test.drop v).identify a b).neighbors x := by
  intro y hy
  obtain ⟨hylive, _, _, _, hadj⟩ := (NamedTest.mem_neighbors _ _ _).mp hy
  exact (NamedTest.mem_neighbors _ _ _).mpr ⟨hylive, hadj⟩

omit [Fintype V] in
/-- A third vertex loses the edge to the deleted centre, and loses at least
one more neighbour if it saw both identified ends. -/
theorem degree_drop_two {v a b x : V} (hxb : x ≠ b) (hav : a ≠ v) (hbv : b ≠ v)
    (ha : a ∈ P.test.neighbors x) (hb : b ∈ P.test.neighbors x) (hv : v ∈ P.test.neighbors x) :
    ((P.merge v a b).test.neighbors x).card + 2 ≤ (P.test.neighbors x).card := by
  have ha' : a ∈ (P.test.drop v).neighbors x := by
    rw [NamedTest.neighbors_drop]
    exact Finset.mem_erase.mpr ⟨hav, ha⟩
  have hb' : b ∈ (P.test.drop v).neighbors x := by
    rw [NamedTest.neighbors_drop]
    exact Finset.mem_erase.mpr ⟨hbv, hb⟩
  have h₁ := (P.test.drop v).neighbors_identify_card_lt ha' hb' hxb
  have h₂ := Finset.card_le_card (P.merge_neighbors_subset (v := v) (a := a) (b := b) (x := x))
  rw [NamedTest.neighbors_drop, Finset.card_erase_of_mem hv] at h₁
  have hp := Finset.card_pos.mpr ⟨v, hv⟩
  omega

omit [Fintype V] in
theorem degree_drop_one {v a b x : V} (hxb : x ≠ b) (hv : v ∈ P.test.neighbors x) :
    ((P.merge v a b).test.neighbors x).card + 1 ≤ (P.test.neighbors x).card := by
  have h₁ := (P.test.drop v).neighbors_identify_card_le (a := a) hxb
  have h₂ := Finset.card_le_card (P.merge_neighbors_subset (v := v) (a := a) (b := b) (x := x))
  rw [NamedTest.neighbors_drop, Finset.card_erase_of_mem hv] at h₁
  have hp := Finset.card_pos.mpr ⟨v, hv⟩
  omega

omit [Fintype V] in
theorem removed_of_degree_drop {H : SupportedGraph V} {v a b x : V} (hH : H.Below (P.merge v a b))
    (minimum : x ∈ H.live → 5 ≤ (H.test.neighbors x).card)
    (small : ((P.merge v a b).test.neighbors x).card < 5) : x ∉ H.live := by
  intro hx
  exact (not_le_of_gt small) ((minimum hx).trans
    (Finset.card_le_card (neighbors_mono hH x)))

end SupportedGraph

end FiveMinus.Discharge
