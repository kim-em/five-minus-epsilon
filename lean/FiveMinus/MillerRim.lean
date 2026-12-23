module

public import FiveMinus.MillerCap
public import FiveMinus.MillerCycle
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm
import TauCeti.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! The old disc rim in the capped sphere and the graph of two intersecting
cycles. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap Equiv
open scoped Classical

noncomputable section

variable {D : Type*} [Fintype D] {M : RotationSystem D}

theorem capOldFaces_iff (P : M.Disc) (f : P.cap.Face) :
    f ∈ P.capOldFaces ↔ ∃ F : P.InnerFaces, P.capFaceEquiv f = .inl F := by
  rw [RotationSystem.Disc.capOldFaces, Finset.mem_image]
  constructor
  · rintro ⟨a, _, rfl⟩
    exact ⟨a, P.capFaceEquiv.apply_symm_apply _⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Finset.mem_univ _, P.capFaceEquiv.injective ((P.capFaceEquiv.apply_symm_apply _).trans ha.symm)⟩

@[simp] theorem capOldFaces_old (P : M.Disc) (d : D) :
    P.cap.face (.inl d) ∈ P.capOldFaces ↔ M.face d ≠ P.outside := by
  by_cases h : M.face d = P.outside <;>
    simp [capOldFaces_iff, RotationSystem.Disc.capFaceAt, h]

@[simp] theorem capOldFaces_outSpoke (P : M.Disc) (i : P.OutsideDarts) :
    P.cap.face (P.outSpoke i) ∉ P.capOldFaces := by
  simp [capOldFaces_iff, RotationSystem.Disc.capFaceAt, RotationSystem.Disc.outSpoke]

@[simp] theorem capOldFaces_inSpoke (P : M.Disc) (i : P.OutsideDarts) :
    P.cap.face (P.inSpoke i) ∉ P.capOldFaces := by
  simp [capOldFaces_iff, RotationSystem.Disc.capFaceAt, RotationSystem.Disc.inSpoke]

/-- The old outside face becomes a cycle separating the cap from the old
triangles. -/
def rimCycle (P : M.Disc) : P.cap.Cycle P.OutsideDarts where
  next := P.outsideNext
  next_connected := P.outsideNext_sameCycle
  length := P.length
  forward := ⟨fun i => .inl i.val, fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
  distinct := fun i j h => Subtype.ext (P.simple i.property j.property (P.cap_old_tail_eq_iff.mp h))
  path i := by
    apply P.cap_old_head_tail_eq_iff.mpr
    change M.tail (M.rev i.val) = M.tail (M.rot (M.rev i.val))
    exact (M.tail_rot _).symm
  noReverse := by
    intro i j h
    have h' := Sum.inl.inj h
    have ht : M.tail (P.outsideNext j).val = M.tail i.val := by
      change M.tail (M.rot (M.rev j.val)) = _
      rw [M.tail_rot, ← h']
    have hj : P.outsideNext j = i := Subtype.ext (P.simple (P.outsideNext j).property i.property ht)
    have hai : M.tail (P.outsideNext i).val = M.tail j.val := by
      change M.tail (M.rot (M.rev i.val)) = _
      rw [M.tail_rot, h', M.rev_invol]
    have hj' : P.outsideNext i = j := Subtype.ext (P.simple (P.outsideNext i).property j.property hai)
    have hclosed (x : P.OutsideDarts) (hx : x = i ∨ x = j) :
        P.outsideNext x = i ∨ P.outsideNext x = j := by rcases hx with rfl | rfl; exact .inr hj'; exact .inl hj
    have hall : ∀ x : P.OutsideDarts, x = i ∨ x = j := by
      intro x
      have hh := P.outsideNext_sameCycle i x
      have hbij : ∀ y, (P.outsideNext y = i ∨ P.outsideNext y = j) = (y = i ∨ y = j) := by
        intro y
        apply propext
        constructor
        · rintro (he | he)
          · exact .inr (P.outsideNext.injective (he.trans hj.symm))
          · exact .inl (P.outsideNext.injective (he.trans hj'.symm))
        · exact hclosed y
      exact (hh.apply_eq_of_apply_eq (f := fun y => y = i ∨ y = j) hbij) ▸ Or.inl rfl
    have hcard := Fintype.card_le_of_injective (fun x : P.OutsideDarts => if x = i then true else false) (by
      intro x y hxy
      rcases hall x with hx | hx <;> rcases hall y with hy | hy <;> rw [hx, hy] at hxy ⊢
      · by_contra hn
        have hjne : j ≠ i := fun e => hn e.symm
        simp only [ite_true, ite_eq_right hjne, Bool.true_eq_false] at hxy
      · by_contra hn
        simp only [ite_true, ite_eq_right hn, Bool.false_eq_true] at hxy)
    rw [Fintype.card_bool] at hcard
    exact (show 3 ≤ Fintype.card P.OutsideDarts from P.length).not_gt (by omega)

variable {I : Type*} [Fintype I]

omit [Fintype D] in
private theorem head_rev_eq (M : RotationSystem D) (d : D) : M.head (M.rev d) = M.tail d :=
  congrArg M.tail (M.rev_invol d)

/-- The graph consisting of the edges of a rotation-system cycle. -/
def cycleGraph (M : RotationSystem D) (C : M.Cycle I) : SimpleGraph M.Vertex :=
  fromEdgeSet (Set.range (fun i => s(M.tail (C.forward i), M.head (C.forward i))))

omit [Fintype D] in
theorem cycleGraph_le (hm : SimplePrimal M) (C : M.Cycle I) : cycleGraph M C ≤ primal M := by
  intro u v h
  obtain ⟨d, he⟩ := h.1
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hm.no_loop _, C.forward d, rfl, rfl⟩
  · exact (show (primal M).Adj (M.tail (C.forward d)) (M.head (C.forward d)) from
      ⟨hm.no_loop _, C.forward d, rfl, rfl⟩).symm

omit [Fintype D] in
theorem cycleGraph_edgeSet (hm : SimplePrimal M) (C : M.Cycle I) :
    (cycleGraph M C).edgeSet = Set.range (fun i => s(M.tail (C.forward i), M.head (C.forward i))) := by
  apply edgeSet_fromEdgeSet_of_subset (G := primal M)
  rintro _ ⟨i, rfl⟩
  exact ⟨hm.no_loop _, C.forward i, rfl, rfl⟩

omit [Fintype D] in
theorem cycleGraph_support (hm : SimplePrimal M) (C : M.Cycle I) :
    (cycleGraph M C).support = Set.range (M.tail ∘ C.forward) := by
  ext v
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨i, hi⟩ := (cycleGraph_edgeSet hm C ▸ show s(v,u) ∈ (cycleGraph M C).edgeSet from h)
    rcases Sym2.eq_iff.mp hi with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨i, h⟩
    · exact ⟨C.next i, (C.path i).symm.trans h⟩
  · rintro ⟨i, rfl⟩
    exact ⟨M.head (C.forward i), ⟨⟨i, rfl⟩, hm.no_loop _⟩⟩

theorem cycleGraph_boundary (hm : SimplePrimal M) (hs : M.Sphere) (C : M.Cycle I) (i : I) :
    cycleGraph M C = boundary M (leftFaces M C i) := by
  ext u v
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h.1
    have h' := (boundary_dart_iff M hm (leftFaces M C i) (C.forward j)).mpr
      ((cut_edge_iff M C hs i (C.forward j)).mpr ⟨j, rfl⟩)
    rcases Sym2.eq_iff.mp hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h'
    · exact h'.symm
  · intro h
    obtain ⟨_, d, rfl, rfl, h'⟩ := h
    obtain ⟨j, hj⟩ := (cut_edge_iff M C hs i d).mp h'
    change M.edge (C.forward j) = M.edge d at hj
    rcases (M.rev_invol.sameCycle_iff _ _).mp (M.edge_eq_iff.mp hj) with he | he
    · exact ⟨⟨j, by dsimp only; rw [he]⟩, hm.no_loop _⟩
    · exact ⟨⟨j, by dsimp only; rw [he, head_rev_eq]; exact Sym2.eq_swap⟩, hm.no_loop _⟩

omit [Fintype D] in
theorem cycleGraph_dart_iff (hm : SimplePrimal M) (C : M.Cycle I) (d : D) :
    (cycleGraph M C).Adj (M.tail d) (M.head d) ↔
      d ∈ Set.range C.forward ∨ M.rev d ∈ Set.range C.forward := by
  constructor
  · rintro ⟨⟨i, he⟩, _⟩
    rcases Sym2.eq_iff.mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact .inl ⟨i, hm.unique_dart ht hh⟩
    · exact .inr ⟨i, hm.unique_dart ht ((head_rev_eq M d).symm ▸ hh)⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨⟨i, by dsimp only; rw [hi]⟩, hm.no_loop _⟩
    · exact ⟨⟨i, by dsimp only; rw [hi, head_rev_eq]; exact Sym2.eq_swap⟩, hm.no_loop _⟩

theorem capRim_boundary (P : M.Disc) (hm : SimplePrimal M) :
    cycleGraph P.cap (rimCycle P) = boundary P.cap (P.capOldFaces : Set P.cap.Face) := by
  have hcut (d : P.CapDarts) :
      (cycleGraph P.cap (rimCycle P)).Adj (P.cap.tail d) (P.cap.head d) ↔
        (P.cap.face d ∈ P.capOldFaces) ≠ (P.cap.face (P.cap.rev d) ∈ P.capOldFaces) := by
    rw [cycleGraph_dart_iff (P.cap_simple hm)]
    rcases d with d | (i | i)
    · have hmem (e : D) : Sum.inl e ∈ Set.range (rimCycle P).forward ↔ M.face e = P.outside :=
        ⟨fun ⟨j, hj⟩ => (Sum.inl.inj hj) ▸ j.property, fun he => ⟨⟨e, he⟩, rfl⟩⟩
      rw [P.cap_rev_old, hmem, hmem]
      simp only [capOldFaces_old]
      have hd : ¬(M.face d = P.outside ∧ M.face (M.rev d) = P.outside) := by
        rintro ⟨h, h'⟩
        exact (rimCycle P).noReverse ⟨d, h⟩ ⟨M.rev d, h'⟩ (by
          change Sum.inl d = Sum.inl (M.rev (M.rev d))
          rw [M.rev_invol])
      by_cases h₁ : M.face d = P.outside <;> by_cases h₂ : M.face (M.rev d) = P.outside <;> simp_all
    · change P.outSpoke i ∈ _ ∨ P.cap.rev (P.outSpoke i) ∈ _ ↔ (P.cap.face (P.outSpoke i) ∈ P.capOldFaces) ≠
        (P.cap.face (P.inSpoke i) ∈ P.capOldFaces)
      have hn (j : P.OutsideDarts ⊕ P.OutsideDarts) :
          Sum.inr j ∉ Set.range (rimCycle P).forward := by
        rintro ⟨k, hk⟩
        cases hk
      simp only [P.cap_rev_out, capOldFaces_outSpoke, capOldFaces_inSpoke,
        show P.outSpoke i ∉ _ from hn (.inl i), show P.inSpoke i ∉ _ from hn (.inr i),
        or_self, ne_self_iff_false]
    · change P.inSpoke i ∈ _ ∨ P.cap.rev (P.inSpoke i) ∈ _ ↔ (P.cap.face (P.inSpoke i) ∈ P.capOldFaces) ≠
        (P.cap.face (P.outSpoke i) ∈ P.capOldFaces)
      have hn (j : P.OutsideDarts ⊕ P.OutsideDarts) :
          Sum.inr j ∉ Set.range (rimCycle P).forward := by
        rintro ⟨k, hk⟩
        cases hk
      simp only [P.cap_rev_in, capOldFaces_outSpoke, capOldFaces_inSpoke,
        show P.outSpoke i ∉ _ from hn (.inl i), show P.inSpoke i ∉ _ from hn (.inr i),
        or_self, ne_self_iff_false]
  ext u v
  constructor
  · intro h
    obtain ⟨_, d, rfl, rfl⟩ := cycleGraph_le (P.cap_simple hm) (rimCycle P) h
    exact (boundary_dart_iff P.cap (P.cap_simple hm) _ d).mpr ((hcut d).mp h)
  · intro h
    obtain ⟨_, d, rfl, rfl, hd⟩ := h
    exact (hcut d).mpr hd

private theorem cycleGraph_hamiltonian (hm : SimplePrimal M) (C : M.Cycle I) :
    ((cycleGraph M C).induce (cycleGraph M C).support).IsHamiltonian := by
  let K := cycleGraph M C
  let f : I ≃ K.support := Equiv.ofBijective
    (fun i => ⟨M.tail (C.forward i), (cycleGraph_support hm C).symm ▸ ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => C.distinct (congrArg Subtype.val h), by
      rintro ⟨v, hv⟩
      obtain ⟨i, hi⟩ := (cycleGraph_support hm C ▸ hv)
      exact ⟨i, Subtype.ext hi⟩⟩
  let σ := f.permCongr C.next
  have hc : 3 ≤ Fintype.card K.support := (Fintype.card_congr f) ▸ C.length
  have hσ : σ.IsCycleOn (↑(Finset.univ : Finset K.support) : Set K.support) := by
    refine ⟨by simp, ?_⟩
    intro x _ y _
    exact (Perm.sameCycle_permCongr_iff C.next f).mpr (C.next_connected _ _)
  have hAdj (v : K.support) : (K.induce K.support).Adj v (σ v) := by
    obtain ⟨i, rfl⟩ := f.surjective v
    rw [show σ (f i) = f (C.next i) by simp [σ, Equiv.permCongr_apply]]
    change K.Adj (M.tail (C.forward i)) (M.tail (C.forward (C.next i)))
    rw [← C.path]
    exact ⟨⟨i, rfl⟩, hm.no_loop _⟩
  apply (isHamiltonian_iff_cycleGraph_isContained hc).mpr
  simpa using cycleGraph_isContained_of_isCycleOn hσ hAdj

private theorem cycleGraph_covering_walk (hm : SimplePrimal M) (C : M.Cycle I)
    {K : SimpleGraph M.Vertex} (hK : cycleGraph M C ≤ K) :
    ∃ (v : M.Vertex) (c : K.Walk v v), c.IsCycle ∧ ∀ x, x ∈ c.support ↔ x ∈ (cycleGraph M C).support := by
  let A := cycleGraph M C
  have hc : 3 ≤ Fintype.card A.support := by
    let f : I ↪ A.support :=
      ⟨fun i => ⟨M.tail (C.forward i), (cycleGraph_support hm C).symm ▸ ⟨i, rfl⟩⟩,
        fun _ _ h => C.distinct (congrArg Subtype.val h)⟩
    exact C.length.trans (Fintype.card_le_of_injective f f.injective)
  have hne : Fintype.card A.support ≠ 1 := by omega
  obtain ⟨v, c, hhc⟩ := cycleGraph_hamiltonian hm C hne
  let φ : A.induce A.support →g K :=
    (Hom.ofLE hK).comp (Embedding.induce A.support).toHom
  refine ⟨φ v, c.map φ, hhc.isCycle.map Subtype.val_injective, ?_⟩
  intro x
  rw [Walk.support_map, List.mem_map]
  exact ⟨fun ⟨a, _, he⟩ => he ▸ a.property, fun h => ⟨⟨x, h⟩, hhc.mem_support _, rfl⟩⟩

private theorem reachable_within {V : Type*} {K : SimpleGraph V} {s : Set V}
    {a b : V} (p : K.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s)
    (x y : s) (hx : x.val ∈ p.support) (hy : y.val ∈ p.support) :
    (K.induce s).Reachable x y := by
  let p' := p.induce s hp
  apply p'.reachable_of_mem_support
  · have h : x ∈ p.support.attachWith (fun v => v ∈ s) hp := by simpa using hx
    simpa [p'] using h
  · have h : y ∈ p.support.attachWith (fun v => v ∈ s) hp := by simpa using hy
    simpa [p'] using h

private theorem cycle_walk_avoiding {V : Type*} {K : SimpleGraph V} {z : V}
    {c : K.Walk z z} (hc : c.IsCycle) (v : V) :
    ∃ (a b : V) (p : K.Walk a b), ∀ x, x ∈ p.support ↔ x ∈ c.support ∧ x ≠ v := by
  by_cases hv : v ∈ c.support
  · let r := c.rotate v hv
    have hr : r.IsCycle := hc.rotate hv
    have htail : ¬ r.tail.Nil := by
      have := hr.three_le_length
      rw [← Walk.length_eq_zero_iff, Walk.length_tail]
      omega
    let p := r.tail.dropLast
    have happ : p.support ++ [v] = r.tail.support := Walk.support_dropLast_concat htail
    have hsplit : v :: (p.support ++ [v]) = r.support := by
      rw [happ, r.cons_support_tail hr.not_nil]
    have hnodup := hr.isPath_tail.support_nodup
    rw [← happ, List.nodup_append'] at hnodup
    have hnot : v ∉ p.support := fun h => hnodup.2.2 h (by simp)
    refine ⟨_, _, p, fun x => ?_⟩
    rw [← c.mem_support_rotate_iff v hv, ← hsplit]
    constructor
    · exact fun h => ⟨by simp [h], fun he => hnot (he ▸ h)⟩
    · rintro ⟨h, hn⟩
      simpa [hn] using h
  · exact ⟨z, z, c, fun x => ⟨fun h => ⟨h, fun e => hv (e ▸ h)⟩, And.left⟩⟩

/-- Two cycles sharing at least two vertices give a two-connected retained
graph, even if either cycle uses edges absent from the other. -/
theorem cycle_union_connected (hm : SimplePrimal M) {J : Type*} [Fintype J]
    (C : M.Cycle I) (B : M.Cycle J)
    (hcommon : ∃ a b : M.Vertex, a ≠ b ∧
      a ∈ (cycleGraph M C).support ∩ (cycleGraph M B).support ∧
      b ∈ (cycleGraph M C).support ∩ (cycleGraph M B).support) :
    let G := cycleGraph M C ⊔ cycleGraph M B
    3 ≤ Fintype.card G.support ∧ (G.induce G.support).Preconnected ∧
      ∀ v : G.support, ((G.induce G.support).induce {w | w ≠ v}).Preconnected := by
  let A := cycleGraph M C
  let T := cycleGraph M B
  let G := A ⊔ T
  have hSup : G.support = A.support ∪ T.support := by
    ext x
    change (∃ y, A.Adj x y ∨ T.Adj x y) ↔ (∃ y, A.Adj x y) ∨ (∃ y, T.Adj x y)
    simp only [exists_or]
  let f : I ↪ G.support :=
    ⟨fun i => ⟨M.tail (C.forward i), hSup.symm ▸ Or.inl ((cycleGraph_support hm C).symm ▸ ⟨i, rfl⟩)⟩,
      fun _ _ h => C.distinct (congrArg Subtype.val h)⟩
  obtain ⟨z, c, hc, hcSupport⟩ := cycleGraph_covering_walk hm C (K := G) le_sup_left
  obtain ⟨w, d, hd, hdSupport⟩ := cycleGraph_covering_walk hm B (K := G) le_sup_right
  obtain ⟨a, b, hab, ha, hb⟩ := hcommon
  refine ⟨C.length.trans (Fintype.card_le_of_injective f f.injective), ?_, ?_⟩
  · let u : G.support := ⟨a, hSup.symm ▸ Or.inl ha.1⟩
    suffices ∀ x : G.support, (G.induce G.support).Reachable x u by
      intro x y
      exact (this x).trans (this y).symm
    intro x
    have hx' : x.val ∈ A.support ∪ T.support := hSup ▸ x.property
    rcases hx' with hx | hx
    · exact reachable_within c (fun _ h => hSup.symm ▸ Or.inl ((hcSupport _).mp h)) x u
        ((hcSupport _).mpr hx) ((hcSupport _).mpr ha.1)
    · exact reachable_within d (fun _ h => hSup.symm ▸ Or.inr ((hdSupport _).mp h)) x u
        ((hdSupport _).mpr hx) ((hdSupport _).mpr ha.2)
  · intro v
    let s : Set M.Vertex := {x | x ∈ G.support ∧ x ≠ v.val}
    let p : G.induce s →g (G.induce G.support).induce {w | w ≠ v} :=
      ⟨fun x => ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩,
        fun h => h⟩
    have hp : Function.Surjective p := by
      rintro ⟨⟨x, hx⟩, hn⟩
      exact ⟨⟨x, hx, fun h => hn (Subtype.ext h)⟩, rfl⟩
    have he : ∃ r : s, r.val ∈ A.support ∩ T.support := by
      by_cases h : a = v.val
      · exact ⟨⟨b, hSup.symm ▸ Or.inl hb.1, fun h' => hab (h.trans h'.symm)⟩, hb⟩
      · exact ⟨⟨a, hSup.symm ▸ Or.inl ha.1, h⟩, ha⟩
    obtain ⟨r, hr⟩ := he
    obtain ⟨_, _, c', hc'⟩ := cycle_walk_avoiding hc v.val
    obtain ⟨_, _, d', hd'⟩ := cycle_walk_avoiding hd v.val
    have hreach (x : s) : (G.induce s).Reachable x r := by
      have hx' : x.val ∈ A.support ∪ T.support := hSup ▸ x.property.1
      rcases hx' with hx | hx
      · exact reachable_within (s := s) c' (fun t h => ⟨hSup.symm ▸ Or.inl ((hcSupport _).mp ((hc' t).mp h).1),
          ((hc' t).mp h).2⟩) x r ((hc' _).mpr ⟨(hcSupport _).mpr hx, x.property.2⟩)
          ((hc' _).mpr ⟨(hcSupport _).mpr hr.1, r.property.2⟩)
      · exact reachable_within (s := s) d' (fun t h => ⟨hSup.symm ▸ Or.inr ((hdSupport _).mp ((hd' t).mp h).1),
          ((hd' t).mp h).2⟩) x r ((hd' _).mpr ⟨(hdSupport _).mpr hx, x.property.2⟩)
          ((hd' _).mpr ⟨(hdSupport _).mpr hr.2, r.property.2⟩)
    intro x y
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    exact ((hreach x).trans (hreach y).symm).map p

/-- A separator using a spoke meets the old rim at two distinct vertices. -/
theorem cap_spoke_intersection (P : M.Disc) (hm : SimplePrimal M) (C : P.cap.Cycle I)
    (h : ∃ i, C.forward i ∉ Set.range (Sum.inl : D → P.CapDarts)) :
    ∃ a b : P.cap.Vertex, a ≠ b ∧
      a ∈ (cycleGraph P.cap C).support ∩ (cycleGraph P.cap (rimCycle P)).support ∧
      b ∈ (cycleGraph P.cap C).support ∩ (cycleGraph P.cap (rimCycle P)).support := by
  have hm' := P.cap_simple hm
  have hib (i : P.OutsideDarts) :
      P.capVertexEquiv (P.cap.tail (P.inSpoke i)) = none := rfl
  have hob (i : P.OutsideDarts) :
      P.capVertexEquiv (P.cap.head (P.outSpoke i)) = none := rfl
  have hIn (d : P.CapDarts) (hd : P.capVertexEquiv (P.cap.tail d) = none) :
      ∃ i, d = P.inSpoke i := by
    rcases d with d | i | i
    · change some (M.tail d) = none at hd
      cases hd
    · change some (M.tail i.val) = none at hd
      cases hd
    · exact ⟨i, rfl⟩
  have hp (i : I) : P.cap.head (C.forward (C.next.symm i)) = P.cap.tail (C.forward i) := by
    simpa only [Equiv.apply_symm_apply] using C.path (C.next.symm i)
  have hcenter : ∃ i, P.capVertexEquiv (P.cap.tail (C.forward i)) = none := by
    obtain ⟨i, hi⟩ := h
    cases he : C.forward i with
    | inl d => exact (hi ⟨d, he.symm⟩).elim
    | inr j =>
      cases j with
      | inl a =>
        exact ⟨C.next i, by rw [← C.path i, he]; exact hob a⟩
      | inr a =>
        exact ⟨i, by rw [he]; exact hib a⟩
  obtain ⟨i, hi⟩ := hcenter
  obtain ⟨a, ha⟩ := hIn _ hi
  have he : P.capVertexEquiv (P.cap.tail (P.cap.rev (C.forward (C.next.symm i)))) = none :=
    (congrArg P.capVertexEquiv (hp i)).trans hi
  obtain ⟨b, hb'⟩ := hIn _ he
  have hb : C.forward (C.next.symm i) = P.outSpoke b := by
    simpa only [P.cap.rev_invol _, P.cap_rev_in] using congrArg P.cap.rev hb'
  have hOutTail (j : P.OutsideDarts) : P.cap.tail (P.outSpoke j) = P.cap.tail (.inl j.val) := by
    simpa only [P.cap_rot_out] using (P.cap.tail_rot (P.outSpoke j)).symm
  have hhead : P.cap.tail (C.forward (C.next i)) = P.cap.tail (.inl a.val) := by
    rw [← C.path, ha, RotationSystem.head, P.cap_rev_in, hOutTail]
  have hdiff : C.next i ≠ C.next.symm i := by
    intro eh
    apply C.noReverse (C.next.symm i) i
    apply hm'.unique_dart
    · exact (congrArg (P.cap.tail ∘ C.forward) eh.symm).trans (C.path i).symm
    · exact (hp i).trans (head_rev_eq P.cap (C.forward i)).symm
  have h' : P.cap.tail (C.forward (C.next i)) ≠ P.cap.tail (C.forward (C.next.symm i)) :=
    fun eq => hdiff (C.distinct eq)
  rw [cycleGraph_support hm' C, cycleGraph_support hm' (rimCycle P)]
  exact ⟨_, _, h', ⟨⟨C.next i, rfl⟩, ⟨a, hhead.symm⟩⟩,
    ⟨⟨C.next.symm i, rfl⟩, ⟨b, by rw [hb, hOutTail]; rfl⟩⟩⟩

end

end FiveMinus.Miller
