module

public import FiveMinus.StarFour

@[expose] public section

/-! Deletion and identification steps used to obtain the zero attachment tests. -/

namespace FiveMinus

open Finset
open scoped Classical

namespace FourCycle

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : Finset V}
variable (C : FourCycle G s) (L : StarEvaluation V)

/-- The original inequalities after deleting the indicated cycle vertices. -/
def stage (R : Finset (Fin 4)) : NamedTest V := NamedTest.ofGraph G (s \ R.map C.vertex)

@[simp] theorem mem_stage (R : Finset (Fin 4)) (x : V) :
    x ∈ (C.stage R).live ↔ x ∈ s ∧ x ∉ R.map C.vertex := by
  simp [stage, NamedTest.ofGraph]

@[simp] theorem vertex_mem_stage (R : Finset (Fin 4)) (i : Fin 4) :
    C.vertex i ∈ (C.stage R).live ↔ i ∉ R := by simp [C.live i]

@[simp] theorem stage_univ : C.stage univ = C.outside := rfl

@[simp] theorem stage_singleton (i : Fin 4) :
    C.stage {i} = C.initial.drop (C.vertex i) := by
  change NamedTest.ofGraph G (s \ ({i} : Finset (Fin 4)).map C.vertex) =
    NamedTest.ofGraph G (s.erase (C.vertex i))
  congr 1
  ext x
  simp only [map_singleton, mem_sdiff, mem_singleton, mem_erase]
  tauto

@[simp] theorem stage_drop (R : Finset (Fin 4)) (i : Fin 4) :
    (C.stage R).drop (C.vertex i) = C.stage (insert i R) := by
  change NamedTest.ofGraph G ((s \ R.map C.vertex).erase (C.vertex i)) =
    NamedTest.ofGraph G (s \ (insert i R).map C.vertex)
  congr 1
  ext x
  simp only [map_insert, mem_sdiff, mem_insert, mem_erase]
  tauto

theorem contact_mem_stage (R : Finset (Fin 4)) (p : C.Contact) : p.val ∈ (C.stage R).live := by
  obtain ⟨hs, hc⟩ := C.mem_outside.mp (C.contact_live p)
  exact (C.mem_stage _ _).mpr ⟨hs, fun h => hc (Finset.map_subset_map.mpr (subset_univ R) h)⟩

theorem stage_degree_lt {R : Finset (Fin 4)} {i j : Fin 4}
    (hj : j ∈ R) (hij : G.Adj (C.vertex i) (C.vertex j)) :
    ((C.stage R).neighbors (C.vertex i)).card < 5 := by
  have hsub : (C.stage R).neighbors (C.vertex i) ⊆
      (C.initial.neighbors (C.vertex i)).erase (C.vertex j) := by
    intro x hx
    have h := (NamedTest.mem_neighbors _ _ _).mp hx
    obtain ⟨hxs, hxR⟩ := (C.mem_stage _ _).mp h.1
    exact mem_erase.mpr ⟨fun e => hxR (e ▸ mem_map_of_mem C.vertex hj),
      (NamedTest.mem_neighbors _ _ _).mpr ⟨hxs, h.2⟩⟩
  rw [← C.five i]
  exact (card_le_card hsub).trans_lt (card_erase_lt_of_mem (C.vertex_neighbor hij))

/-- The tests admitted by the planar drawing during the four-cycle argument. A pair involving
an interior cycle vertex can be identified, with that vertex's name removed. -/
structure ReductionPlan (C : FourCycle G s) (L : StarEvaluation V) : Prop where
  initial : ∀ i, L.CanRepeat C.initial (C.vertex i)
  merged : ∀ {i a : Fin 4} {R : Finset (Fin 4)} {b : V}, i ∈ R → a ∉ R →
    G.Adj (C.vertex i) (C.vertex a) → b ∈ C.initial.neighbors (C.vertex i) →
    b ∈ (C.stage R).live → C.vertex a ≠ b → ∀ {j : Fin 4}, j ∉ R → j ≠ a → C.vertex j ≠ b →
      let t := (C.stage R).identify (C.vertex a) b
      L.CanRepeat t (C.vertex j) ∧ L.admissible (t.drop (C.vertex j))

variable {C L}

/-- An equality imposed at a degree-five vertex has zero value after that vertex is deleted. -/
private theorem initial_pair_zero (h : C.ReductionPlan L) (hint : ∀ i, C.vertex i ∉ L.rim)
    (hzero : L.value C.initial = 0) (i : Fin 4) {p q : V}
    (hp : p ∈ C.initial.neighbors (C.vertex i)) (hq : q ∈ C.initial.neighbors (C.vertex i))
    (hpq : p ≠ q) : L.value ((C.stage {i}).event p {q} ∅) = 0 := by
  rw [C.stage_singleton]
  exact L.pair_of_zero (C.live i) (hint i) (fun _ _ e => SimpleGraph.Adj.symm e)
    G.irrefl (fun _ => ⟨id, id⟩) (h.initial i) hp hq hpq (C.five i) hzero

/-- The degree-five zero test after identifying a cycle neighbour with another neighbour. -/
theorem initial_merge_zero (h : C.ReductionPlan L) (hint : ∀ i, C.vertex i ∉ L.rim)
    (hzero : L.value C.initial = 0) {i a : Fin 4} {b : V} (hia : G.Adj (C.vertex i) (C.vertex a))
    (hb : b ∈ C.initial.neighbors (C.vertex i)) (hab : C.vertex a ≠ b) :
    L.value ((C.stage {i}).identify (C.vertex a) b) = 0 := by
  have ha := C.vertex_neighbor hia
  have nz : a ≠ i := fun e => G.irrefl (e ▸ hia)
  have ha' : C.vertex a ∈ (C.stage {i}).live := (C.vertex_mem_stage _ _).mpr (by simpa using nz)
  have hb' : b ∈ (C.stage {i}).live := by
    rw [C.stage_singleton, NamedTest.live_drop, mem_erase]
    obtain ⟨hbmem, hbadj⟩ := (NamedTest.mem_neighbors _ _ _).mp hb
    exact ⟨hbadj.ne.symm, hbmem⟩
  rw [← L.identify _ ha' hb' hab (hint a)]
  exact initial_pair_zero h hint hzero i hb ha hab.symm

/-- After an identification, the degree of a third cycle vertex is no greater than it was at
the corresponding stage before identification. A zero test remains zero on deleting such a
vertex of degree below five. -/
theorem merge_step_zero (h : C.ReductionPlan L) (hint : ∀ i, C.vertex i ∉ L.rim)
    {i a j : Fin 4} {R : Finset (Fin 4)} {b : V} (hi : i ∈ R) (ha : a ∉ R)
    (hia : G.Adj (C.vertex i) (C.vertex a)) (hb : b ∈ C.initial.neighbors (C.vertex i))
    (hbmem : b ∈ (C.stage R).live) (hab : C.vertex a ≠ b)
    (hj : j ∉ R) (hja : j ≠ a) (hjb : C.vertex j ≠ b)
    (hdegree : (((C.stage R).identify (C.vertex a) b).neighbors (C.vertex j)).card < 5)
    (hzero : L.value ((C.stage R).identify (C.vertex a) b) = 0) :
    L.value ((C.stage (insert j R)).identify (C.vertex a) b) = 0 := by
  let t := (C.stage R).identify (C.vertex a) b
  have hja' : C.vertex j ≠ C.vertex a := fun h => hja (C.vertex.injective h)
  obtain ⟨hrep, hdrop⟩ := h.merged hi ha hia hb hbmem hab hj hja hjb
  have hv : C.vertex j ∈ t.live := mem_erase.mpr ⟨hja', (C.vertex_mem_stage _ _).mpr hj⟩
  have hs {x y : V} (e : t.apart x y) : t.apart y x := by
    obtain ⟨u, hu, v, hv, ux, vy, e⟩ := e
    exact ⟨v, hv, u, hu, vy, ux, SimpleGraph.Adj.symm e⟩
  have he (x : V) : ¬ t.equal (C.vertex j) x ∧ ¬ t.equal x (C.vertex j) := by
    simp [t, NamedTest.identify, stage, NamedTest.ofGraph]
  have hl : ¬ t.apart (C.vertex j) (C.vertex j) := by
    rintro ⟨u, hu, v, hv, uj, vj, e⟩
    have heq {x : V} (hx : NamedTest.replace (C.vertex a) b x = C.vertex j) : x = C.vertex j := by
      by_cases hxa : x = C.vertex a
      · simp [NamedTest.replace, hxa, hjb.symm] at hx
      · simpa [NamedTest.replace, hxa] using hx
    have hu' := heq uj
    have hv' := heq vj
    subst u; subst v
    exact G.irrefl e
  have hz := L.drop_of_zero hv (hint j) (fun _ _ e => hs e) hl he hrep hdegree hdrop hzero
  have hstage : L.value (t.drop (C.vertex j)) =
      L.value ((C.stage (insert j R)).identify (C.vertex a) b) := by
    rw [← C.stage_drop]
    apply L.congr
    · ext x; simp only [t, NamedTest.live_drop, NamedTest.live_identify, mem_erase]; tauto
    · exact (C.stage R).satisfies_identify_drop hja'
  exact hstage.symm.trans hz

end FourCycle
end FiveMinus
