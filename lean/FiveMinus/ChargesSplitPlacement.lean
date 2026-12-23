module

public import FiveMinus.ChargesSplitChords
public import FiveMinus.ChargesSingletonFilling
public import FiveMinus.ChargesRestoreFacial
public import FiveMinus.ChargesSplitNeighborhood

@[expose] public section

/-! The discarded spokes determine the singleton counts and the locations
required by the splitting inequality. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Restored

open FiveMinus.Discharge FiveMinus.Discharge.MapNeighbors Split Finset
open scoped Classical

variable {D : Type*} [Fintype D] {M : RotationSystem D} (R : M.Restored) (hs : M.SimpleEdges)
variable (L : FiveSpokes M) (center : L.center = R.v)
variable (a : L.neighbor 0 = R.a) (b : L.neighbor 2 = R.b)
variable (F : R.retained.Facial) (sphere : M.Sphere)

local instance (priority := 2000) : DecidableEq M.Vertex := Classical.decEq _

include center in
theorem center_neighbor (i : Fin 5) : R.v ∈ R.original.test.neighbors (L.neighbor i) := by
  have e : R.original.graph.Adj (L.neighbor i) R.v := by
    rw [R.originalGraph, ← center]
    exact ⟨L.noLoop i, M.rev (L.spoke i), rfl,
      (congrArg M.tail (M.rev_invol (L.spoke i))).trans (L.central i)⟩
  exact (NamedTest.mem_neighbors _ _ _).mpr ⟨R.original.supported e.symm, e⟩

include a b in
theorem flank_neighbors (tri₀ : M.perimeter (M.face (L.spoke 1)) = 3)
    (tri₁ : M.perimeter (M.face (L.spoke 2)) = 3) :
    R.a ∈ R.original.test.neighbors (L.neighbor 1) ∧
      R.b ∈ R.original.test.neighbors (L.neighbor 1) := by
  have fs (i : Fin 5) : M.facePerm (M.rev (L.spoke i)) = L.spoke (i + 1) := by
    change M.rot (M.rev (M.rev (L.spoke i))) = _
    rw [M.rev_invol, L.next]
  have distinct : ∀ i : Fin 5, i + 1 ≠ i := by decide
  have side (i : Fin 5) (tri : M.perimeter (M.face (L.spoke (i + 1))) = 3) :
      R.original.graph.Adj (L.neighbor (i + 1)) (L.neighbor i) := by
    let d := M.facePerm (L.spoke (i + 1))
    have next : M.facePerm d = M.rev (L.spoke i) :=
      M.facePerm.injective ((FaceCycles.triangle_return M (L.spoke (i + 1)) tri).trans (fs i).symm)
    rw [R.originalGraph]
    exact ⟨L.neighbor_ne (distinct i), d,
      M.tail_facePerm _, (M.tail_facePerm d).symm.trans (congrArg M.tail next)⟩
  have e₀ : R.original.graph.Adj (L.neighbor 1) R.a := a ▸ side 0 tri₀
  have e₁ : R.original.graph.Adj R.b (L.neighbor 1) := b ▸ side 1 tri₁
  exact ⟨(NamedTest.mem_neighbors _ _ _).mpr ⟨R.original.supported e₀.symm, e₀⟩,
    (NamedTest.mem_neighbors _ _ _).mpr ⟨R.original.supported e₁, e₁.symm⟩⟩

include center a in
theorem unused_of_omitted_spoke {i : Fin 5} (h₀ : i ≠ 0)
    (omitName : L.neighbor i ∉ R.identified.live) :
    ∀ p : R.retained.Dart, M.tail p.val ≠ L.neighbor i := by
  intro p hp
  rcases R.model_live_iff.mp (hp ▸ R.graphModel.supported p.property) with h | h | h
  · exact L.noLoop i (h.trans center.symm)
  · exact L.neighbor_ne h₀ (h.trans a.symm)
  · exact omitName h

include center a in
theorem omitted_spoke_placement {i : Fin 5} (h₀ : i ≠ 0)
    (omitName : L.neighbor i ∉ R.identified.live) {f : R.retained.map.Face}
    (owner : F.faceOwner sphere (M.face (L.spoke i)) = f) :
    L.neighbor i ∈ F.fillingInterior sphere f :=
  F.head_mem_fillingInterior sphere f (L.spoke i) owner (R.unused_of_omitted_spoke L center a h₀ omitName)

theorem singleton_chords_degree {x : M.Vertex} {f : R.retained.map.Face}
    (p : (F.fillingMap f).Vertex) (hp : p ∉ (F.filling sphere f).rim)
    (name : F.fillingVertex sphere f p = x) (horder : (F.filling sphere f).order = 1) :
    (F.filling sphere f).deficiency = ((R.original.test.neighbors x).card : ℤ) +
      ((F.filling sphere f).singletonChords ((F.fillingCycle f).side_simpleEdges sphere hs _) p).card - 3 := by
  rw [(F.filling sphere f).singleton_deficiency ((F.fillingCycle f).side_simpleEdges sphere hs _) hp horder, F.filling_degree sphere f p hp, name,
    ← supported_neighbors_card hs R.originalGraph]

include hs center a b in
theorem yz_singleton_deficiency {i j : Fin 5} (hne : i ≠ j)
    (j₀ : j ≠ 0) (j₂ : j ≠ 2)
    (hx : L.neighbor i ∈ F.fillingInterior sphere (R.retained.map.face R.p))
    (owner : F.faceOwner sphere (M.face (L.spoke j)) = R.retained.map.face R.p)
    (singleton : (F.filling sphere (R.retained.map.face R.p)).order = 1) :
    ∃ chords : ℕ, 1 ≤ chords ∧
      (F.filling sphere (R.retained.map.face R.p)).deficiency =
        ((R.original.test.neighbors (L.neighbor i)).card : ℤ) + chords - 3 := by
  obtain ⟨p, hp, he⟩ := (F.mem_fillingInterior sphere _).mp hx
  have hc := F.discarded_singletonChord sphere _ hs owner
    (R.spoke_discarded hs L center a b j₀ j₂) (v := p) (by rw [L.central j, he]; exact (L.noLoop i).symm)
    (by rw [he]; exact L.neighbor_ne hne.symm)
  exact ⟨_, Finset.one_le_card.mpr ⟨_, hc⟩, R.singleton_chords_degree hs F sphere p hp he singleton⟩

include hs center a b in
theorem x_off_rim_neighbors {rim : Finset M.Vertex} (ha : R.a ∉ rim) (hv : R.v ∉ rim) (hb : R.b ∉ rim)
    (onlyB : (R.identified.interior rim).card = 1)
    (hx : L.neighbor 1 ∈ F.fillingInterior sphere (R.retained.map.face (R.retained.map.rev R.q)))
    (singleton : (F.filling sphere (R.retained.map.face (R.retained.map.rev R.q))).order = 1)
    (tri₀ : M.perimeter (M.face (L.spoke 1)) = 3) (tri₁ : M.perimeter (M.face (L.spoke 2)) = 3) :
    R.original.test.neighbors (L.neighbor 1) \ rim = {R.a, R.v, R.b} := by
  have no := F.unused_of_mem_fillingInterior sphere _ hx
  have owner := (R.split_owners hs L center a b F sphere).1
  have hdiscard := R.spoke_discarded hs L center a b (i := 1) (by decide) (by decide)
  have hrev := F.faceOwner_eq_of_reach sphere (Relation.EqvGen.rel _ _
    (Retained.FillingStep.discarded (S := R.retained) _ hdiscard))
  have dOwner := hrev.symm.trans owner
  ext y
  constructor
  · intro hy
    obtain ⟨hN, hR⟩ := Finset.mem_sdiff.mp hy
    have e : M.underlyingGraph.Adj (L.neighbor 1) y :=
      R.originalGraph ▸ ((NamedTest.mem_neighbors _ _ _).mp hN).2
    obtain ⟨_, d, ht, hh⟩ := e
    obtain ⟨p, hp⟩ := F.neighbor_retained_at_singleton sphere hs ht.symm
      (fun p h => no ((R.retained.vertexEmbedding_range _).mpr ⟨p, h⟩)) dOwner singleton
    rcases R.model_live_iff.mp ((hp.trans hh) ▸ R.graphModel.supported p.property) with hy | hy | hy
    · simp [hy]
    · simp [hy]
    · have hy' := SupportedGraph.only_interior onlyB R.liveB hb hy hR
      simp [hy']
  · intro hy
    change y ∈ insert R.a (insert R.v {R.b}) at hy
    rcases Finset.mem_insert.mp hy with h | hy
    · exact Finset.mem_sdiff.mpr ⟨h.symm ▸ (R.flank_neighbors L a b tri₀ tri₁).1, h.symm ▸ ha⟩
    rcases Finset.mem_insert.mp hy with h | hy
    · exact Finset.mem_sdiff.mpr ⟨h.symm ▸ R.center_neighbor L center 1, h.symm ▸ hv⟩
    · have h := Finset.mem_singleton.mp hy
      exact Finset.mem_sdiff.mpr ⟨h.symm ▸ (R.flank_neighbors L a b tri₀ tri₁).2, h.symm ▸ hb⟩

end FiveMinus.PlaneMap.RotationSystem.Restored
