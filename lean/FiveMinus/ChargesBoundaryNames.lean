module

public import FiveMinus.StarRename

@[expose] public section

/-! Transport a graph's boundary vector through an embedding of its live
names. The graph may have extra unused ambient names. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.NamedTest

open Finset
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] {k : ℕ}
variable (G : SimpleGraph B) (e : A ↪ B) (s : Finset A) (r : Fin k → A)

omit [Fintype A] [Fintype B] in
theorem graphSupport_mem {x : A} :
    e x ∈ (NamedTest.ofGraph G (s.map e)).support (e ∘ r) ↔
      x ∈ (NamedTest.ofGraph (G.comap e) s).support r := by
  simp only [support, ofGraph, Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨y, hy, he⟩ := Finset.mem_map.mp h
      exact Or.inl (e.injective he ▸ hy)
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      exact Or.inr (Finset.mem_image.mpr ⟨i, hi, e.injective he⟩)
  · rintro (h | h)
    · exact Or.inl (Finset.mem_map.mpr ⟨x, h, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

def graphSupportEquiv :
    (NamedTest.ofGraph (G.comap e) s).Alive r ≃
      (NamedTest.ofGraph G (s.map e)).Alive (e ∘ r) :=
  Equiv.ofBijective (fun x => ⟨e x.val, (graphSupport_mem G e s r).mpr x.property⟩) (by
    refine ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    intro y
    have hy := Finset.mem_union.mp y.property
    change y.val ∈ s.map e ∨ y.val ∈ univ.image (e ∘ r) at hy
    have h : ∃ x, e x = y.val := by
      rcases hy with hy | hy
      · obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hy
        exact ⟨x, hx⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
        exact ⟨r i, hi⟩
    obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, (graphSupport_mem G e s r).mp (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩)

theorem boundaryVector_comap (H : SimpleGraph (Fin k)) :
    (NamedTest.ofGraph (G.comap e) s).boundaryVector r H =
      (NamedTest.ofGraph G (s.map e)).boundaryVector (e ∘ r) H := by
  let t := NamedTest.ofGraph (G.comap e) s
  let u := NamedTest.ofGraph G (s.map e)
  let i := graphSupportEquiv G e s r
  have he (x : t.Alive r) : (i x).val ∈ u.live ↔ x.val ∈ t.live := by
    change e x.val ∈ s.map e ↔ x.val ∈ s
    constructor
    · intro h
      obtain ⟨y, hy, h'⟩ := Finset.mem_map.mp h
      exact e.injective h' ▸ hy
    · exact fun h => Finset.mem_map.mpr ⟨_, h, rfl⟩
  have pairs_eq : pairs i (t.filling r).neqs = (u.filling (e ∘ r)).neqs := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := (mem_pairs _ _ _).mp hp
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨_, hx, hy, h⟩ := Finset.mem_filter.mp hxy
      exact Finset.mem_image.mpr ⟨(i x, i y), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (he x).mpr hx, (he y).mpr hy, h⟩, rfl⟩
    · intro hp
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨a, rfl⟩ := i.surjective x
      obtain ⟨b, rfl⟩ := i.surjective y
      obtain ⟨_, ha, hb, h⟩ := Finset.mem_filter.mp hxy
      exact (mem_pairs _ _ _).mpr ⟨s(a,b), Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he a).mp ha, (he b).mp hb, h⟩, rfl⟩, rfl⟩
  have noeqA : (t.filling r).eqs = ∅ := by
    ext q
    constructor
    · intro h
      obtain ⟨xy, hxy, _⟩ := Finset.mem_image.mp h
      exact ((Finset.mem_filter.mp hxy).2.2.2 : False).elim
    · exact fun h => (Finset.notMem_empty _ h).elim
  have noeqB : (u.filling (e ∘ r)).eqs = ∅ := by
    ext q
    constructor
    · intro h
      obtain ⟨xy, hxy, _⟩ := Finset.mem_image.mp h
      exact ((Finset.mem_filter.mp hxy).2.2.2 : False).elim
    · exact fun h => (Finset.notMem_empty _ h).elim
  have ef : (t.filling r).relabel i = u.filling (e ∘ r) := by
    change Filling.mk (i ∘ (t.filling r).rim) (pairs i (t.filling r).eqs) (pairs i (t.filling r).neqs) = _
    have rimeq : i ∘ (t.filling r).rim = (u.filling (e ∘ r)).rim :=
      funext (fun _ => Subtype.ext rfl)
    rw [rimeq, pairs_eq, noeqA]
    have emp : pairs i (∅ : Finset (Sym2 (t.Alive r))) = ∅ := by simp [pairs]
    rw [emp, ← noeqB]
  exact ((t.filling r).projectedVector_relabel i H).symm.trans
    (congrArg (fun f => f.projectedVector H) ef)

end FiveMinus.NamedTest
