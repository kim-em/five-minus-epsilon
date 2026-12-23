module

public import FiveMinus.StarReduction
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The zero tests supplied by the four-cycle deletion sequences, and the resulting obstruction. -/

namespace FiveMinus

open Finset
open scoped Classical

namespace FourCycle

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : Finset V}
variable {C : FourCycle G s} {L : StarEvaluation V}

private theorem stage_erase_drop (C : FourCycle G s) (j : Fin 4) :
    (C.stage (univ.erase j)).drop (C.vertex j) = C.outside := by
  rw [C.stage_drop, insert_erase (mem_univ j), C.stage_univ]

private theorem stage_erase_neighbors (C : FourCycle G s) (j : Fin 4) :
    (C.stage (univ.erase j)).neighbors (C.vertex j) =
      (C.attachments j).map C.contactEmbedding := by
  ext x
  rw [NamedTest.mem_neighbors, C.mem_map_attachments, C.mem_outside, C.mem_stage]
  change ((x ∈ s ∧ x ∉ (univ.erase j).map C.vertex) ∧ G.Adj (C.vertex j) x) ↔ _
  constructor
  · rintro ⟨⟨hs, hr⟩, ha⟩
    refine ⟨⟨hs, ?_⟩, ha⟩
    intro hc
    obtain ⟨i, rfl⟩ := C.mem_vertices.mp hc
    by_cases hi : i = j
    · subst i
      exact G.irrefl ha
    · exact hr (mem_map_of_mem C.vertex (mem_erase.mpr ⟨hi, mem_univ _⟩))
  · rintro ⟨⟨hs, hc⟩, ha⟩
    exact ⟨⟨hs, fun h => hc (Finset.map_subset_map.mpr (subset_univ _) h)⟩, ha⟩

/-- The last merged vertex becomes inequality spokes from its retained contact. -/
theorem merged_last_value (C : FourCycle G s) (L : StarEvaluation V) (j : Fin 4) (p : C.Contact) :
    L.value ((C.stage (univ.erase j)).identify (C.vertex j) p.val) =
      L.value (C.contactEvent p ∅ (C.attachments j)) := by
  let t := C.stage (univ.erase j)
  have hp := C.contact_mem_stage (univ.erase j) p
  have hj : C.vertex j ∈ t.live := (C.vertex_mem_stage _ _).mpr (notMem_erase _ _)
  have hv : C.vertex j ∉ C.outside.live := fun h => (C.mem_outside.mp h).2
    (C.mem_vertices.mpr ⟨j, rfl⟩)
  have hjp : C.vertex j ≠ p.val := (C.contact_ne_vertex p j).symm
  apply L.congr
  · change (t.drop (C.vertex j)).live = C.outside.live
    rw [C.stage_erase_drop]
  · intro f
    change (t.identify (C.vertex j) p.val).Satisfies f ↔
      (C.outside.event p.val ∅ ((C.attachments j).map C.contactEmbedding)).Satisfies f
    rw [NamedTest.satisfies_identify _ hp hjp]
    have hs := t.satisfies_drop_star hj (fun _ _ e => SimpleGraph.Adj.symm e)
      (fun _ => ⟨id, id⟩) (f ∘ NamedTest.replace (C.vertex j) p.val)
    rw [← hs]
    simp only [t, C.stage_erase_drop, C.stage_erase_neighbors]
    rw [← NamedTest.satisfies_identify _ (mem_insert_of_mem (C.contact_live p)) hjp]
    exact NamedTest.satisfies_star_identify C.outside hv (C.contact_live p)
      (fun x hx => (C.mem_map_attachments j x).mp hx |>.1) f

private theorem adjacent_contact_zero_of_order (h : C.ReductionPlan L)
    (hint : ∀ i, C.vertex i ∉ L.rim) (hzero : L.value C.initial = 0)
    {i j a b : Fin 4} (hij : G.Adj (C.vertex i) (C.vertex j))
    (hai : G.Adj (C.vertex a) (C.vertex i)) (hba : G.Adj (C.vertex b) (C.vertex a))
    (ha : a ∉ ({i} : Finset (Fin 4))) (hj : j ∉ ({a, i} : Finset (Fin 4)))
    (hb : b ∉ ({a, i} : Finset (Fin 4))) (hbj : b ≠ j)
    (hR : ({b, a, i} : Finset (Fin 4)) = univ.erase j)
    {p : C.Contact} (hp : p ∈ C.attachments i) :
    L.value (C.contactEvent p ∅ (C.attachments j)) = 0 := by
  have hj0 : j ∉ ({i} : Finset (Fin 4)) := fun hmem => hj (mem_insert_of_mem hmem)
  have haj : a ≠ j := fun e => hj (e ▸ mem_insert_self a ({i} : Finset (Fin 4)))
  have hzero0 := initial_merge_zero h hint hzero hij (C.contact_neighbor hp)
    (C.contact_ne_vertex p j).symm
  have hd0 := ((C.stage {i}).neighbors_identify_card_le
    (a := C.vertex j) (b := p.val) (v := C.vertex a) (C.contact_ne_vertex p a).symm).trans_lt
    (C.stage_degree_lt (R := {i}) (by simp) hai)
  have hzero1 := merge_step_zero h hint (R := {i}) (by simp) hj0 hij (C.contact_neighbor hp)
    (C.contact_mem_stage _ p) (C.contact_ne_vertex p j).symm ha haj
    (C.contact_ne_vertex p a).symm hd0 hzero0
  have hd1 := ((C.stage {a, i}).neighbors_identify_card_le
    (a := C.vertex j) (b := p.val) (v := C.vertex b) (C.contact_ne_vertex p b).symm).trans_lt
    (C.stage_degree_lt (R := {a, i}) (by simp) hba)
  have hzero2 := merge_step_zero h hint (R := {a, i}) (by simp) hj hij (C.contact_neighbor hp)
    (C.contact_mem_stage _ p) (C.contact_ne_vertex p j).symm hb hbj
    (C.contact_ne_vertex p b).symm hd1 hzero1
  rw [hR, C.merged_last_value L j p] at hzero2
  exact hzero2

/-- An attachment of a cycle vertex has zero inequality value against the contacts of the
next cycle vertex. -/
theorem next_contact_zero (h : C.ReductionPlan L) (hint : ∀ i, C.vertex i ∉ L.rim)
    (hzero : L.value C.initial = 0) (i : Fin 4) {p : C.Contact} (hp : p ∈ C.attachments i) :
    L.value (C.contactEvent p ∅ (C.attachments (i + 1))) = 0 := by
  apply adjacent_contact_zero_of_order h hint hzero (a := i + 3) (b := i + 2)
    (C.step i) _ _ _ _ _ _ _ hp
  · simpa only [show i + 3 + 1 = i by omega] using C.step (i + 3)
  · simpa only [show i + 2 + 1 = i + 3 by omega] using C.step (i + 2)
  · simp
  · simp
  · simp
  · omega
  · ext x; simp only [mem_erase, mem_univ, and_true, mem_insert, mem_singleton]; omega

/-- The same zero inequality test with the preceding cycle vertex. -/
theorem prev_contact_zero (h : C.ReductionPlan L) (hint : ∀ i, C.vertex i ∉ L.rim)
    (hzero : L.value C.initial = 0) (i : Fin 4) {p : C.Contact} (hp : p ∈ C.attachments (i + 1)) :
    L.value (C.contactEvent p ∅ (C.attachments i)) = 0 := by
  apply adjacent_contact_zero_of_order h hint hzero (a := i + 2) (b := i + 3)
    (C.step i).symm _ _ _ _ _ _ _ hp
  · simpa only [show i + 1 + 1 = i + 2 by omega] using (C.step (i + 1)).symm
  · simpa only [show i + 2 + 1 = i + 3 by omega] using (C.step (i + 2)).symm
  · simp
  · simp
  · simp
  · omega
  · ext x; simp only [mem_erase, mem_univ, and_true, mem_insert, mem_singleton]; omega

private theorem stage_opposites_live (C : FourCycle G s) (x : V) :
    x ∈ (C.stage {0, 2}).live ↔ x ∈ C.outside.live ∨ x = C.vertex 1 ∨ x = C.vertex 3 := by
  rw [C.mem_stage, C.mem_outside]
  constructor
  · rintro ⟨hs, hn⟩
    by_cases hc : x ∈ C.vertices
    · obtain ⟨i, rfl⟩ := C.mem_vertices.mp hc
      fin_cases i
      · exact (hn (by simp)).elim
      · exact Or.inr (Or.inl rfl)
      · exact (hn (by simp)).elim
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨hs, hc⟩
  · rintro (⟨hs, hc⟩ | rfl | rfl)
    · exact ⟨hs, fun h => hc (Finset.map_subset_map.mpr (subset_univ _) h)⟩
    · exact ⟨C.live 1, by simp⟩
    · exact ⟨C.live 3, by simp⟩

/-- With the other two cycle vertices deleted, identification of the remaining opposite
vertices unites their two sets of spokes. -/
theorem opposite_merge_value (C : FourCycle G s) (L : StarEvaluation V)
    (hchord : ¬ G.Adj (C.vertex 1) (C.vertex 3)) :
    L.value ((C.stage {0, 2}).identify (C.vertex 1) (C.vertex 3)) =
      L.value (C.outside.star (C.vertex 3)
        (((C.attachments 1) ∪ (C.attachments 3)).map C.contactEmbedding)) := by
  let a := C.vertex 1
  let b := C.vertex 3
  let t := C.stage {0, 2}
  let U := ((C.attachments 1) ∪ (C.attachments 3)).map C.contactEmbedding
  have hab : a ≠ b := fun e => (by decide : (1 : Fin 4) ≠ 3) (C.vertex.injective e)
  have ha (x : V) (hx : x ∈ C.outside.live) : x ≠ a := fun e => (C.mem_outside.mp hx).2
    (e ▸ C.mem_vertices.mpr ⟨1, rfl⟩)
  have hb (x : V) (hx : x ∈ C.outside.live) : x ≠ b := fun e => (C.mem_outside.mp hx).2
    (e ▸ C.mem_vertices.mpr ⟨3, rfl⟩)
  have hout {x : V} (hx : x ∈ C.outside.live) : x ∈ t.live :=
    (C.stage_opposites_live x).mpr (Or.inl hx)
  have ham : a ∈ t.live := (C.stage_opposites_live a).mpr (Or.inr (Or.inl rfl))
  have hbm : b ∈ t.live := (C.stage_opposites_live b).mpr (Or.inr (Or.inr rfl))
  have hU (x : V) : x ∈ U ↔ x ∈ C.outside.live ∧ (G.Adj a x ∨ G.Adj b x) := by
    simp only [U, map_union, mem_union, C.mem_map_attachments]
    change (_ ∧ G.Adj a x) ∨ (_ ∧ G.Adj b x) ↔ _
    tauto
  apply L.congr
  · change (t.live.erase a) = insert b C.outside.live
    ext x
    simp only [mem_erase, mem_insert]
    change (x ≠ a ∧ x ∈ (C.stage {0, 2}).live) ↔ _
    rw [C.stage_opposites_live]
    constructor
    · rintro ⟨hna, h | h | h⟩
      · exact Or.inr h
      · exact (hna h).elim
      · exact Or.inl h
    · rintro (rfl | h)
      · exact ⟨hab.symm, Or.inr (Or.inr rfl)⟩
      · exact ⟨ha _ h, Or.inl h⟩
  · intro f
    rw [NamedTest.satisfies_identify t hbm hab]
    have hfix {x : V} (hx : x ∈ C.outside.live) : NamedTest.replace a b x = x := by
      simp [NamedTest.replace, ha x hx]
    have hfa : NamedTest.replace a b (C.vertex 1) = b := by simp [a, NamedTest.replace]
    have hfb : NamedTest.replace a b (C.vertex 3) = b := by
      change NamedTest.replace a b b = b
      simp [NamedTest.replace, hab.symm]
    have hfa' : NamedTest.replace a b a = b := hfa
    have hfb' : NamedTest.replace a b b = b := hfb
    constructor
    · rintro ⟨hne, heq⟩
      constructor
      · intro x hx y hy e
        have hcontact (w : V) (hw : w ∈ U) : f b ≠ f w := by
          obtain ⟨hw', ha' | hb'⟩ := (hU w).mp hw
          · simpa only [Function.comp_apply, hfa', hfix hw'] using hne a ham w (hout hw') ha'
          · simpa only [Function.comp_apply, hfb', hfix hw'] using hne b hbm w (hout hw') hb'
        rcases e with ⟨hx', hy', e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
        · simpa only [Function.comp_apply, hfix hx', hfix hy'] using hne x (hout hx') y (hout hy') e
        · exact hcontact y e
        · exact (hcontact x e).symm
      · intro x hx y hy e
        exact e.2.2.elim
    · rintro ⟨hne, heq⟩
      have houtStar {x : V} (hx : x ∈ C.outside.live) :
          x ∈ (C.outside.star b U).live := mem_insert_of_mem hx
      have hbStar : b ∈ (C.outside.star b U).live := mem_insert_self _ _
      have hcontact (w : V) (hw : w ∈ C.outside.live) (he : G.Adj a w ∨ G.Adj b w) :
          f b ≠ f w := hne b hbStar w (houtStar hw) (Or.inr (Or.inl ⟨rfl, (hU w).mpr ⟨hw, he⟩⟩))
      constructor
      · intro x hx y hy h
        have hx' := (C.stage_opposites_live x).mp hx
        have hy' := (C.stage_opposites_live y).mp hy
        rcases hx' with hx' | rfl | rfl <;> rcases hy' with hy' | rfl | rfl
        · simpa only [Function.comp_apply, hfix hx', hfix hy'] using
            hne x (houtStar hx') y (houtStar hy') (Or.inl ⟨hx', hy', h⟩)
        · simpa only [Function.comp_apply, hfa, hfix hx'] using (hcontact x hx' (Or.inl h.symm)).symm
        · simpa only [Function.comp_apply, hfb, hfix hx'] using (hcontact x hx' (Or.inr h.symm)).symm
        · simpa only [Function.comp_apply, hfa, hfix hy'] using hcontact y hy' (Or.inl h)
        · exact (G.irrefl h).elim
        · exact (hchord h).elim
        · simpa only [Function.comp_apply, hfb, hfix hy'] using hcontact y hy' (Or.inr h)
        · exact (hchord h.symm).elim
        · exact (G.irrefl h).elim
      · intro x hx y hy h
        exact h.elim

/-- If the opposite vertices are nonadjacent, the star uniting their contacts has zero
value. The middle vertex loses a neighbour count when its two neighbours are identified. -/
theorem opposite_star_zero (h : C.ReductionPlan L) (hint : ∀ i, C.vertex i ∉ L.rim)
    (hzero : L.value C.initial = 0) (hchord : ¬ G.Adj (C.vertex 1) (C.vertex 3)) :
    L.value (C.outside.star (C.vertex 3)
      (((C.attachments 1) ∪ (C.attachments 3)).map C.contactEmbedding)) = 0 := by
  have h03 : G.Adj (C.vertex 0) (C.vertex 3) := (C.step 3).symm
  have hab : C.vertex 1 ≠ C.vertex 3 := fun e => (by decide : (1 : Fin 4) ≠ 3) (C.vertex.injective e)
  have hz := initial_merge_zero h hint hzero (C.step 0) (C.vertex_neighbor h03) hab
  have h1 : C.vertex 1 ∈ (C.stage {0}).neighbors (C.vertex 2) :=
    (NamedTest.mem_neighbors _ _ _).mpr ⟨(C.vertex_mem_stage _ _).mpr (by decide), (C.step 1).symm⟩
  have h3 : C.vertex 3 ∈ (C.stage {0}).neighbors (C.vertex 2) :=
    (NamedTest.mem_neighbors _ _ _).mpr ⟨(C.vertex_mem_stage _ _).mpr (by decide), C.step 2⟩
  have hdeg : (((C.stage {0}).identify (C.vertex 1) (C.vertex 3)).neighbors (C.vertex 2)).card < 5 := by
    have h23 : C.vertex 2 ≠ C.vertex 3 := fun e => (by decide : (2 : Fin 4) ≠ 3) (C.vertex.injective e)
    refine ((C.stage {0}).neighbors_identify_card_lt h1 h3 h23).trans_le ?_
    rw [C.stage_singleton, NamedTest.neighbors_drop, ← C.five 2]
    exact Finset.card_le_card (erase_subset _ _)
  have h23 : C.vertex 2 ≠ C.vertex 3 := fun e => (by decide : (2 : Fin 4) ≠ 3) (C.vertex.injective e)
  have hz' := merge_step_zero h hint (R := {0}) (by simp) (by decide : (1 : Fin 4) ∉ ({0} : Finset (Fin 4)))
    (C.step 0) (C.vertex_neighbor h03) ((C.vertex_mem_stage _ _).mpr (by decide)) hab
    (by decide : (2 : Fin 4) ∉ ({0} : Finset (Fin 4))) (by decide : (2 : Fin 4) ≠ 1) h23 hdeg hz
  have hswap : insert 2 ({0} : Finset (Fin 4)) = {0, 2} := by rw [pair_comm]
  rw [hswap, C.opposite_merge_value L hchord] at hz'
  exact hz'

/-- Four degree-five interior vertices of a zero-valued rooted simple graph cannot form a
cycle when the smaller tests are admissible and vertices 1 and 3 are nonadjacent. -/
theorem obstruction (h : C.ReductionPlan L) (htests : C.AttachmentPlan L)
    (hint : ∀ i, C.vertex i ∉ L.rim) (hzero : L.value C.initial = 0)
    (hbase : 0 < L.value C.outside)
    (no13 : ¬ G.Adj (C.vertex 1) (C.vertex 3)) : False := by
  let T := C.attachmentTests L htests (hint 3)
  refine four_fives_obstruction T (C.attachments 0) (C.attachments 1 ∪ C.attachments 3)
    hbase (C.card_attachments_le_three 0) ?_ (opposite_star_zero h hint hzero no13)
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact prev_contact_zero h hint hzero 0 hp
  · exact next_contact_zero h hint hzero 3 hp

/-- Four fives cannot form a cycle in a rooted critical graph when its local planar tests
are admissible and the numbered opposite vertices 1 and 3 are nonadjacent. -/
theorem obstruction_of_critical (h : C.ReductionPlan L) (htests : C.AttachmentPlan L)
    (hint : ∀ i, C.vertex i ∉ L.rim) (hcritical : L.RootedCritical G s)
    (no13 : ¬ G.Adj (C.vertex 1) (C.vertex 3)) : False := by
  refine obstruction h htests hint hcritical.zero ?_ no13
  apply hcritical.deletion_pos (r := C.outside.live)
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => (C.mem_outside.mp hx).1, ?_⟩
    intro eq
    have hz : C.vertex 0 ∈ C.outside.live := eq.symm ▸ C.live 0
    exact (C.mem_outside.mp hz).2 (C.mem_vertices.mpr ⟨0, rfl⟩)
  · intro x hx
    refine C.mem_outside.mpr ⟨hcritical.rim_live hx, ?_⟩
    rintro hc
    obtain ⟨i, rfl⟩ := C.mem_vertices.mp hc
    exact hint i hx

end FourCycle
end FiveMinus
