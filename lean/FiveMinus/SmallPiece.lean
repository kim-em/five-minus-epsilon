module

public import FiveMinus.StarWitness
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! A critical piece with no interior vertex has a chord. One interior
vertex contributes at least five additional edges. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset Polynomial
open scoped Classical
universe u
variable {k m l : ℕ} {H : SimpleGraph (Fin k)}

theorem Filling.vector_unit {X : Type} [Finite X] (t : Filling (Fin k) X)
    (h : ∀ q : ℕ, 0 < q → ∀ c : Fin k → Fin q, Respects H (Setoid.ker c) → t.count c = 1) :
    t.projectedVector H = Pi.single (discrete H) 1 := by
  let R : Setoid (Fin k) → Polynomial ℝ := Pi.single (Setoid.ker id) 1
  have obs (q : ℕ) (hq : 0 < q) (c : Fin k → Fin q) (hc : Respects H (Setoid.ker c)) :
      readPartitionPolynomial t.partitionCoeff c q = readPartitionPolynomial R c q := by
    have he := t.partitionCoeff_count c
    rw [Nat.card_fin, h q hq c hc] at he
    rw [he]
    unfold readPartitionPolynomial
    rw [sum_eq_single (Setoid.ker id)]
    · have le : Setoid.ker id ≤ Setoid.ker c := fun _ _ eq => congrArg c eq
      simp [R,le]
    · intro a _ ne
      simp [R, Pi.single_eq_of_ne ne]
    · simp
  funext i
  change (t.partitionCoeff i.val.val).eval 5 = _
  rw [partitionCoeff_ext_at_five H _ R obs i]
  by_cases h : i = discrete H
  · subst i
    simp [R,discrete]
  · have ne : i.val.val ≠ Setoid.ker id := fun e => h (Subtype.ext (Subtype.ext e))
    simp [R,Pi.single_eq_of_ne ne,Pi.single_eq_of_ne h]

theorem cycle_edges (hk : 3 ≤ k) : (cycleGraph k).edgeFinset.card = k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  have he := (cycleGraph (n+3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  omega

def rimPairs (H : SimpleGraph (Fin k)) (m : ℕ) :=
  pairs (Sum.inl : Fin k → Fin k ⊕ Fin m) H.edgeFinset

theorem rimPairs_card : (rimPairs H m).card = H.edgeFinset.card :=
  pairs_card ⟨Sum.inl, Sum.inl_injective⟩ _

theorem rim_cycle_count (hk : 3 ≤ k) : (rimPairs (cycleGraph k) m).card = k := by
  rw [rimPairs_card]
  refine Eq.trans ?_ (cycle_edges hk)
  congr 1
  ext e
  simp

theorem rimPairs_sub {e : Finset (Sym2 (Fin k ⊕ Fin m))}
    (rim : ∀ ⦃i j⦄, H.Adj i j → (components e).Adj (.inl i) (.inl j)) :
    rimPairs H m ⊆ e := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := (mem_pairs _ _ _).mp ha
  induction z using Sym2.ind with
  | mk i j => exact (rim (mem_edgeFinset.mp hz)).1

theorem rimPairs_unit (h : m = 0) :
    (ordinary (rimPairs H m)).fill.projectedVector H = Pi.single (discrete H) 1 := by
  subst m
  apply Filling.vector_unit
  intro q _ c hc
  let f : Fin k ⊕ Fin 0 → Fin q := Sum.elim c Fin.elim0
  let t := (ordinary (rimPairs H 0)).fill
  have hf : t.Allows c f := by
    refine ⟨⟨fun i => rfl, fun a ha => (notMem_empty _ ha).elim⟩, ?_⟩
    apply (avoids_pairs _ _ _).mpr
    intro e he
    induction e using Sym2.ind with
    | mk i j => exact fun h => hc i j (mem_edgeFinset.mp he) (by simpa [f] using h)
  let _ : Unique {g // t.Allows c g} :=
    ⟨⟨f,hf⟩, fun g => Subtype.ext (funext fun x => by
      cases x with
      | inl i => exact g.property.1.1 i
      | inr j => exact Fin.elim0 j)⟩
  exact Nat.card_unique

theorem Decomposition.Witness.chord {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {o : Outside (cycleGraph k) W} {d : Decomposition G o l}
    {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {hs : d.original = ordinary s} {p : Piece s}
    (w : d.Witness s hs p) (hk : 3 ≤ k) (h : p.order = 0) :
    1 ≤ Area.defect k p.order p.edges.card := by
  have strict : k < p.edges.card := by
    by_contra! small
    have eq : rimPairs (cycleGraph k) p.order = p.edges :=
      eq_of_subset_of_card_le (rimPairs_sub w.rim) (by rwa [rim_cycle_count hk])
    have hu : d.target s hs p = Pi.single (discrete (cycleGraph k)) 1 := by
      unfold Decomposition.target
      rw [← Filling.projectedVector_eq_word]
      unfold Piece.fill
      rw [← eq]
      exact rimPairs_unit h
    have hz := w.vanishes
    rw [hu,w.unit] at hz
    exact one_ne_zero hz
  unfold Area.defect
  have ho : (p.order : ℚ) = 0 := by exact_mod_cast h
  rw [ho]
  have hh : (k : ℚ) + 1 ≤ p.edges.card := by exact_mod_cast strict
  push_cast
  linarith

theorem count_spokes {e : Finset (Sym2 (Fin k ⊕ Fin m))}
    (rim : ∀ ⦃i j⦄, (cycleGraph k).Adj i j → (components e).Adj (.inl i) (.inl j))
    (hk : 3 ≤ k) (v : Fin m)
    (degree : 5 ≤ ((NamedTest.ofGraph (components e) univ).neighbors (.inr v)).card) :
    k + 5 ≤ e.card := by
  let S := (NamedTest.ofGraph (components e) univ).neighbors (.inr v)
  let f := fun x : Fin k ⊕ Fin m => s(Sum.inr v,x)
  have dis : Disjoint (rimPairs (cycleGraph k) m) (S.image f) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    obtain ⟨z,_,eq⟩ := (mem_pairs _ _ _).mp ha
    induction z using Sym2.ind with
    | mk i j =>
      rcases Sym2.eq_iff.mp (show s(Sum.inl i,Sum.inl j) = s(Sum.inr v,x) from eq) with h|h
      · cases h.1
      · cases h.2
  have sub : rimPairs (cycleGraph k) m ∪ S.image f ⊆ e := by
    apply union_subset (rimPairs_sub rim)
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (show (components e).Adj (.inr v) x from (NamedTest.mem_neighbors _ _ _).mp hx |>.2).1
  have inj : Function.Injective f := by
    intro x y eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact h.2
    · exact h.2.trans h.1
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,rim_cycle_count hk,card_image_of_injective _ inj] at le
  exact (Nat.add_le_add_left degree _).trans le
end FiveMinus
