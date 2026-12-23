module

public import FiveMinus.ChargesIdentify

@[expose] public section

/-! Choose original representatives for the retained edges of the identified
graph. Minimality of the original zero graph forces edges from both ends of
the restored path. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge.SupportedGraph

open Finset
open scoped Classical

variable {V : Type*} {P H R : SupportedGraph V} {a b v : V}

/-- A relabelled supported graph keeps the incidences of the original graph. -/
def relabel (H : SupportedGraph V) (σ : V ≃ V) : SupportedGraph V where
  live := H.live.map σ.toEmbedding
  graph := H.graph.comap σ.symm
  supported := fun h => Finset.mem_map.mpr ⟨_, H.supported h, σ.apply_symm_apply _⟩

theorem relabel_satisfies (H : SupportedGraph V) (σ : V ≃ V) (f : V → ℕ) :
    (H.relabel σ).test.Satisfies f ↔ H.test.Satisfies (f ∘ σ) := by
  constructor
  · intro hs
    refine ⟨fun x hx y hy hxy => ?_, fun _ _ _ _ h => h.elim⟩
    exact hs.1 (σ x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩) (σ y)
      (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (by simpa [relabel, test, NamedTest.ofGraph] using hxy)
  · intro hs
    constructor
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
      exact hs.1 u hu w hw (by simpa [relabel, test, NamedTest.ofGraph] using hxy)
    · exact fun _ _ _ _ h => h.elim

theorem star_empty_satisfies (H : SupportedGraph V) (a : V) (f : V → ℕ) :
    (H.test.star a ∅).Satisfies f ↔ H.test.Satisfies f := by
  constructor
  · intro h
    refine ⟨fun x hx y hy hxy => ?_, fun _ _ _ _ hh => hh.elim⟩
    exact h.1 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) (Or.inl ⟨hx, hy, hxy⟩)
  · intro h
    refine ⟨?_, fun _ _ _ _ hh => hh.2.2.elim⟩
    rintro x _ y _ (⟨hx, hy, hxy⟩ | ⟨_, he⟩ | ⟨_, he⟩)
    · exact h.1 x hx y hy hxy
    · exact (Finset.notMem_empty _ he).elim
    · exact (Finset.notMem_empty _ he).elim

theorem relabel_swap_live (ha : a ∉ H.live) (hb : b ∈ H.live) :
    (H.relabel (Equiv.swap a b)).live = insert a (H.live.erase b) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    by_cases h : y = b
    · subst y
      simp
    · have hya : y ≠ a := fun he => ha (he ▸ hy)
      change Equiv.swap a b y ∈ insert a (H.live.erase b)
      rw [Equiv.swap_apply_of_ne_of_ne hya h]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hy⟩)
  · intro hx
    apply Finset.mem_map.mpr
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨b, hb, Equiv.swap_apply_right _ _⟩
    · exact ⟨x, (Finset.mem_erase.mp hx).2,
        Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ (Finset.mem_erase.mp hx).2))
          (Finset.mem_erase.mp hx).1⟩

/-- The value uses the rim labels only. Renaming a live interior vertex by
an unused interior name follows from the two identifications of one equality
with an isolated name. -/
theorem relabel_swap_value (L : StarEvaluation V) (ha : a ∉ H.live) (hb : b ∈ H.live)
    (haR : a ∉ L.rim) (hbR : b ∉ L.rim) :
    L.value (H.relabel (Equiv.swap a b)).test = L.value H.test := by
  classical
  have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
  let B := H.test.star a ∅
  have ha' : a ∈ B.live := Finset.mem_insert_self _ _
  have hb' : b ∈ B.live := Finset.mem_insert_of_mem hb
  have h₁ : L.value (B.identify a b) = L.value H.test := by
    apply L.congr (t := B.identify a b) (s := H.test)
    · change (insert a H.live).erase a = H.live
      simp [ha]
    · intro f
      rw [NamedTest.satisfies_identify _ hb' hab, star_empty_satisfies]
      have he (x : V) (hx : x ∈ H.live) : (f ∘ NamedTest.replace a b) x = f x := by
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        simp [NamedTest.replace, hxa]
      exact ⟨fun h => ⟨fun x hx y hy hxy => by
        simpa only [he x hx, he y hy] using h.1 x hx y hy hxy, fun _ _ _ _ hh => hh.elim⟩,
        fun h => ⟨fun x hx y hy hxy => by rw [he x hx, he y hy]; exact h.1 x hx y hy hxy,
          fun _ _ _ _ hh => hh.elim⟩⟩
  have h₂ : L.value (B.identify b a) = L.value (H.relabel (Equiv.swap a b)).test := by
    apply L.congr (t := B.identify b a) (s := (H.relabel (Equiv.swap a b)).test)
    · change (insert a H.live).erase b = (H.relabel (Equiv.swap a b)).live
      rw [relabel_swap_live ha hb, Finset.erase_insert_of_ne hab]
    · intro f
      rw [NamedTest.satisfies_identify _ ha' hab.symm, star_empty_satisfies, relabel_satisfies]
      have he (x : V) (hx : x ∈ H.live) :
          (f ∘ NamedTest.replace b a) x = (f ∘ Equiv.swap a b) x := by
        by_cases h : x = b
        · subst x
          simp [NamedTest.replace]
        · have hxa : x ≠ a := fun he => ha (he ▸ hx)
          simp [NamedTest.replace, h, Equiv.swap_apply_of_ne_of_ne hxa h]
      exact ⟨fun h => ⟨fun x hx y hy hxy => by
        rw [← he x hx, ← he y hy]; exact h.1 x hx y hy hxy, fun _ _ _ _ hh => hh.elim⟩,
        fun h => ⟨fun x hx y hy hxy => by rw [he x hx, he y hy]; exact h.1 x hx y hy hxy,
          fun _ _ _ _ hh => hh.elim⟩⟩
  rw [← h₂, ← h₁, ← L.identify _ hb' ha' hab.symm hbR, ← L.identify _ ha' hb' hab haR]
  exact L.event_equal_symm B ha' hb'

theorem merge_live_subset (h : H.Below (P.merge v a b)) : H.live ⊆ P.live := by
  intro x hx
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hx)).2).2

theorem merge_absent_center (h : H.Below (P.merge v a b)) : v ∉ H.live := by
  intro hv
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hv)).2).1 rfl

theorem merge_absent_removed_end (h : H.Below (P.merge v a b)) : a ∉ H.live := by
  intro ha
  exact (Finset.mem_erase.mp (h.1 ha)).1 rfl

private theorem replace_eq_away {x z : V} (hb : z ≠ b) (h : NamedTest.replace a b x = z) : x = z := by
  classical
  by_cases hx : x = a
  · exact (hb.symm (by simpa [NamedTest.replace, hx] using h)).elim
  · simpa [NamedTest.replace, hx] using h

theorem retained_edge_of_away (h : H.Below (P.merge v a b)) {x y : V}
    (hx : x ≠ b) (hy : y ≠ b) (hxy : H.graph.Adj x y) : P.graph.Adj x y := by
  obtain ⟨_, _, _, u, _, w, _, hu, hw, huw⟩ := h.2 hxy
  exact replace_eq_away hx hu ▸ replace_eq_away hy hw ▸ huw

theorem retained_edge_of_merge_end (h : H.Below (P.merge v a b)) {y : V}
    (hy : H.graph.Adj b y) : P.graph.Adj a y ∨ P.graph.Adj b y := by
  classical
  obtain ⟨hby, _, _, u, _, w, _, hu, hw, huw⟩ := h.2 hy
  have hw' := replace_eq_away hby.symm hw
  subst w
  by_cases hu' : u = a
  · exact Or.inl (hu' ▸ huw)
  · have he : u = b := by simpa [NamedTest.replace, hu'] using hu
    exact Or.inr (he ▸ huw)

variable [Fintype V]

/-- Positivity of proper rooted subgraphs forces an edge that only the
removed end could supply. In particular, the identified vertex is retained. -/
theorem removed_end_essential {L : StarEvaluation V} (hP : MinimalZero L R P)
    (hH : H.Below (P.merge v a b)) (hR : R.Below H) (hzero : L.value H.test = 0)
    (hv : v ∈ P.live) : ∃ y, H.graph.Adj b y ∧ P.graph.Adj a y ∧ ¬ P.graph.Adj b y := by
  by_contra! h
  have hb (y : V) (hy : H.graph.Adj b y) : P.graph.Adj b y := by
    rcases retained_edge_of_merge_end hH hy with ha | hb
    · exact h y hy ha
    · exact hb
  have hgraph : H.graph ≤ P.graph := by
    intro x y hxy
    rcases eq_or_ne x b with rfl | hx
    · exact hb y hxy
    rcases eq_or_ne y b with rfl | hy
    · exact (hb x hxy.symm).symm
    · exact retained_edge_of_away hH hx hy hxy
  have hproper : H.Proper P :=
    ⟨⟨merge_live_subset hH, hgraph⟩,
      Or.inl (fun he => (merge_absent_center hH) (he.symm ▸ hv))⟩
  exact (ne_of_gt (hP.positive H hR hproper)) hzero

/-- The other end is essential as well: relabel the merged vertex back to
the removed end if every retained edge could be supplied from there. -/
theorem kept_end_essential {L : StarEvaluation V} (hP : MinimalZero L R P)
    (hH : H.Below (P.merge v a b)) (hR : R.Below H) (hzero : L.value H.test = 0)
    (rimLive : R.live = L.rim) (haR : a ∉ L.rim) (hbR : b ∉ L.rim)
    (hv : v ∈ P.live) (ha : a ∈ P.live) (hva : v ≠ a) :
    ∃ y, H.graph.Adj b y ∧ P.graph.Adj b y ∧ ¬ P.graph.Adj a y := by
  classical
  by_contra! h
  obtain ⟨z, hzb, _, _⟩ := removed_end_essential hP hH hR hzero hv
  have hbl := H.supported hzb
  have hal := merge_absent_removed_end hH
  have hab : a ≠ b := fun he => hal (he.symm ▸ hbl)
  have ha' (y : V) (hy : H.graph.Adj b y) : P.graph.Adj a y := by
    rcases retained_edge_of_merge_end hH hy with ha | hb
    · exact ha
    · exact h y hy hb
  let Q := H.relabel (Equiv.swap a b)
  have hQ : Q.live = insert a (H.live.erase b) := relabel_swap_live hal hbl
  have hgraph : Q.graph ≤ P.graph := by
    intro x y hxy
    have hxy' : H.graph.Adj (Equiv.swap a b x) (Equiv.swap a b y) := hxy
    have hxb : x ≠ b := fun he => hal (by simpa [he] using H.supported hxy')
    have hyb : y ≠ b := fun he => hal (by simpa [he] using H.supported hxy'.symm)
    by_cases hxa : x = a
    · subst x
      have hya : y ≠ a := fun he => Q.graph.irrefl (he ▸ hxy)
      apply ha'
      simpa [Equiv.swap_apply_of_ne_of_ne hya hyb] using hxy'
    by_cases hya : y = a
    · subst y
      refine (ha' x ?_).symm
      simpa [Equiv.swap_apply_of_ne_of_ne hxa hxb] using hxy'.symm
    · apply retained_edge_of_away hH hxb hyb
      simpa [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb] using hxy'
  have hproper : Q.Proper P := by
    have hsub : Q.live ⊆ P.live := by
      rw [hQ]
      exact Finset.insert_subset ha ((Finset.erase_subset _ _).trans (merge_live_subset hH))
    have hnot : v ∉ Q.live := by simp [hQ, hva, merge_absent_center hH]
    exact ⟨⟨hsub, hgraph⟩, Or.inl fun he => hnot (he.symm ▸ hv)⟩
  have hr : R.Below Q := by
    have har : a ∉ R.live := by simpa [rimLive] using haR
    have hbr : b ∉ R.live := by simpa [rimLive] using hbR
    constructor
    · intro x hx
      rw [hQ]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun he => hbr (he ▸ hx), hR.1 hx⟩)
    · intro x y hxy
      have hx := R.supported hxy
      have hy := R.supported hxy.symm
      change H.graph.Adj (Equiv.swap a b x) (Equiv.swap a b y)
      have hxa : x ≠ a := fun he => har (he ▸ hx)
      have hxb : x ≠ b := fun he => hbr (he ▸ hx)
      have hya : y ≠ a := fun he => har (he ▸ hy)
      have hyb : y ≠ b := fun he => hbr (he ▸ hy)
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact hR.2 hxy
  have hQzero := (relabel_swap_value L hal hbl haR hbR).trans hzero
  exact (ne_of_gt (hP.positive Q hr hproper)) hQzero

section Restore

/-- Among parallel representatives to a neighbour of the merged vertex,
keep the edge from `b` when it exists. This rule keeps exactly one. -/
def selectedEdge (P H : SupportedGraph V) (a b x y : V) : Prop :=
  P.graph.Adj x y ∧ H.graph.Adj (NamedTest.replace a b x) (NamedTest.replace a b y) ∧
    (x = a → ¬ P.graph.Adj b y) ∧ (y = a → ¬ P.graph.Adj b x)

omit [Fintype V] in
theorem selectedEdge_symm {x y : V} (h : selectedEdge P H a b x y) : selectedEdge P H a b y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩

omit [Fintype V] in
theorem selectedEdge_exists (hH : H.Below (P.merge v a b)) (hab : a ≠ b) {x y : V}
    (h : H.graph.Adj x y) : ∃ u z, selectedEdge P H a b u z ∧
      NamedTest.replace a b u = x ∧ NamedTest.replace a b z = y := by
  classical
  have ha : a ∉ H.live := merge_absent_removed_end hH
  have hxa : x ≠ a := fun he => ha (he ▸ H.supported h)
  have hya : y ≠ a := fun he => ha (he ▸ H.supported h.symm)
  have incident {t : V} (ht : H.graph.Adj b t) :
      ∃ u, selectedEdge P H a b u t ∧ NamedTest.replace a b u = b := by
    have hta : t ≠ a := fun he => ha (he ▸ H.supported ht.symm)
    by_cases hb : P.graph.Adj b t
    · refine ⟨b, ⟨hb, ?_, ?_, ?_⟩, ?_⟩
      · simpa [NamedTest.replace, hab.symm, hta] using ht
      · simp [hab.symm]
      · simp [hta]
      · simp [NamedTest.replace, hab.symm]
    · have he := (retained_edge_of_merge_end hH ht).resolve_right hb
      exact ⟨a, ⟨he, by simpa [NamedTest.replace, hta] using ht, fun _ => hb,
        (by simp [hta])⟩, by simp [NamedTest.replace]⟩
  by_cases hxb : x = b
  · subst x
    obtain ⟨u, hu, he⟩ := incident h
    exact ⟨u, y, hu, he, by simp [NamedTest.replace, hya]⟩
  by_cases hyb : y = b
  · subst y
    obtain ⟨u, hu, he⟩ := incident h.symm
    exact ⟨x, u, selectedEdge_symm hu, by simp [NamedTest.replace, hxa], he⟩
  refine ⟨x, y, ⟨retained_edge_of_away hH hxb hyb h, ?_, by simp [hxa], by simp [hya]⟩,
    by simp [NamedTest.replace, hxa], by simp [NamedTest.replace, hya]⟩
  simpa [NamedTest.replace, hxa, hya] using h

omit [Fintype V] in
theorem selectedEdge_unique {x y u z : V} (h₁ : selectedEdge P H a b x y)
    (h₂ : selectedEdge P H a b u z)
    (hx : NamedTest.replace a b x = NamedTest.replace a b u)
    (hy : NamedTest.replace a b y = NamedTest.replace a b z) : x = u ∧ y = z := by
  classical
  have first {x y u z : V} (h₁ : selectedEdge P H a b x y)
      (h₂ : selectedEdge P H a b u z)
      (hx : NamedTest.replace a b x = NamedTest.replace a b u)
      (hy : NamedTest.replace a b y = NamedTest.replace a b z) : x = u := by
    by_cases hxa : x = a <;> by_cases hua : u = a
    · exact hxa.trans hua.symm
    · have hub : u = b := by simpa [NamedTest.replace, hxa, hua] using hx.symm
      have hyb : NamedTest.replace a b y ≠ b := by
        intro h
        have ht := h₁.2.1
        rw [h, show NamedTest.replace a b x = b by simp [NamedTest.replace, hxa]] at ht
        exact H.graph.irrefl ht
      have he : y = z := (replace_eq_away hyb rfl).trans (replace_eq_away hyb hy.symm).symm
      exact (h₁.2.2.1 hxa (hub ▸ he ▸ h₂.1)).elim
    · have hxb : x = b := by simpa [NamedTest.replace, hxa, hua] using hx
      have hyb : NamedTest.replace a b z ≠ b := by
        intro h
        have ht := h₂.2.1
        rw [h, show NamedTest.replace a b u = b by simp [NamedTest.replace, hua]] at ht
        exact H.graph.irrefl ht
      have he : y = z := (replace_eq_away hyb hy).trans (replace_eq_away hyb rfl).symm
      exact (h₂.2.2.1 hua (hxb ▸ he ▸ h₁.1)).elim
    · simpa [NamedTest.replace, hxa, hua] using hx
  exact ⟨first h₁ h₂ hx hy, first (selectedEdge_symm h₁) (selectedEdge_symm h₂) hy hx⟩

/-- Restore the two ends and the central path using only the chosen original
representatives. The contracted graph retains the name `b`. -/
def restore (P H : SupportedGraph V) (a v b : V)
    (hva : P.graph.Adj v a) (hvb : P.graph.Adj v b) (hb : b ∈ H.live) : SupportedGraph V where
  live := insert v (insert a H.live)
  graph := {
    Adj x y := selectedEdge P H a b x y ∨
      (x = v ∧ (y = a ∨ y = b)) ∨ (y = v ∧ (x = a ∨ x = b))
    symm := ⟨fun {_ _} h => h.elim (fun e => Or.inl (selectedEdge_symm e))
      (fun e => Or.inr (e.elim Or.inr Or.inl))⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩
      · exact P.graph.irrefl h.1
      all_goals subst x
      all_goals first
        | exact P.graph.irrefl (h₂ ▸ hva)
        | exact P.graph.irrefl (h₂ ▸ hvb)⟩ }
  supported := by
    intro x y h
    rcases h with h | ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩
    · by_cases hxa : x = a
      · subst x
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (by simpa [NamedTest.replace, hxa] using H.supported h.2.1))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)

omit [Fintype V] in
theorem restore_below (hH : H.Below (P.merge v a b)) (hva : P.graph.Adj v a)
    (hvb : P.graph.Adj v b) (hb : b ∈ H.live) : (P.restore H a v b hva hvb hb).Below P := by
  constructor
  · exact Finset.insert_subset (P.supported hva)
      (Finset.insert_subset (P.supported hva.symm) (merge_live_subset hH))
  · intro x y h
    rcases h with h | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact h.1
    · exact hva
    · exact hvb
    · exact hva.symm
    · exact hvb.symm

omit [Fintype V] in
theorem restore_center_neighbors (hH : H.Below (P.merge v a b)) (hva : P.graph.Adj v a)
    (hvb : P.graph.Adj v b) (hb : b ∈ H.live) :
    (P.restore H a v b hva hvb hb).test.neighbors v = {a, b} := by
  classical
  ext x
  rw [NamedTest.mem_neighbors]
  constructor
  · rintro ⟨_, h⟩
    rcases h with h | ⟨_, hx⟩ | ⟨_, he | he⟩
    · have hne : v ≠ a := fun he => P.graph.irrefl (he ▸ hva)
      exact ((merge_absent_center hH) (by simpa [NamedTest.replace, hne] using H.supported h.2.1)).elim
    · simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    · exact (P.graph.irrefl (he ▸ hva)).elim
    · exact (P.graph.irrefl (he ▸ hvb)).elim
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb), Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩

end Restore

end FiveMinus.Discharge.SupportedGraph
