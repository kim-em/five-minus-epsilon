module

public import FiveMinus.Discharge

@[expose] public section

/-! The allocation of gap and neighbour payments on a finite interior graph. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped BigOperators Classical

variable {V O F : Type*} [Fintype V] [Fintype O] [Fintype F]
variable {C : DiscCounts V O F}

/-- The interior neighbour lists come from a loopless undirected graph. -/
structure InteriorGraph (C : DiscCounts V O F) where
  symmetric : ∀ v w, w ∈ C.neighbors v → v ∈ C.neighbors w
  loopless : ∀ v, v ∉ C.neighbors v
  degreeEq : ∀ v, (C.neighbors v).card + C.contact v = C.degree v
  noFour : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    b ∈ C.neighbors a → c ∈ C.neighbors b → d ∈ C.neighbors c → a ∈ C.neighbors d →
    C.degree a = 5 → C.degree b = 5 → C.degree c = 5 → C.degree d = 5 → False

omit [Fintype V] [Fintype O] [Fintype F] in
theorem InteriorGraph.neighborCount (G : InteriorGraph C) (v : V) :
    (C.neighbors v).card ≤ C.degree v := by
  have := G.degreeEq v
  omega

omit [Fintype O] [Fintype F] in
theorem mem_deepFives_iff {v : V} :
    v ∈ C.deepFives ↔ C.degree v = 5 ∧ C.contact v = 0 := by
  simp [DiscCounts.deepFives, DiscCounts.fives]

omit [Fintype O] [Fintype F] in
theorem mem_exposed_nonfive_iff {v : V} :
    v ∈ C.exposed \ C.fives ↔ 0 < C.contact v ∧ C.degree v ≠ 5 := by
  simp [DiscCounts.exposed, DiscCounts.fives]

/-- Every bounded-face corner and every outer visit has its own address. A
triangle here is a sector on neither list of gaps. -/
inductive SectorAddress (C : DiscCounts V O F)
  | triangle
  | outer (visit : O)
  | bounded (face : F) (corner : Fin (C.length face))

/-- One step around a cyclically indexed walk. -/
def advance {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- Gap sectors of deep fives identify distinct corners of the inner graph. -/
structure SectorIncidence (C : DiscCounts V O F) where
  sector : V → Fin 5 → SectorAddress C
  boundary : ∀ f, Fin (C.length f) → V
  outerVertex : ∀ w i o, sector w i = .outer o → C.visit o = w
  boundedVertex : ∀ w i f j, sector w i = .bounded f j → boundary f j = w
  uniqueGap : ∀ w w' i i', w ∈ C.deepFives → w' ∈ C.deepFives →
    sector w i ≠ .triangle → sector w i = sector w' i' → w = w' ∧ i = i'
  adjacentCorners : ∀ f (j : Fin (C.length f)), boundary f (advance j) ∈ C.neighbors (boundary f j)
  simpleFour : ∀ f, C.length f = 4 → Function.Injective (boundary f)

namespace SectorIncidence

variable (S : SectorIncidence C)

def outerPositions (w : V) : Finset (Fin 5) :=
  Finset.univ.filter fun i => ∃ o, S.sector w i = .outer o

def facePositions (f : F) (w : V) : Finset (Fin 5) :=
  Finset.univ.filter fun i => ∃ j, S.sector w i = .bounded f j

def gapPositions (w : V) : Finset (Fin 5) :=
  Finset.univ.filter fun i => S.sector w i ≠ .triangle

omit [Fintype O] [Fintype F] in
theorem cornerCount (hCorners : ∀ f, C.corners f = Finset.univ.image (S.boundary f))
    (f : F) : (C.corners f).card ≤ C.length f := by
  rw [hCorners f]
  exact Finset.card_image_le.trans_eq (by simp)

theorem count_gaps (w : V) :
    (S.gapPositions w).card =
      (S.outerPositions w).card + ∑ f, (S.facePositions f w).card := by
  classical
  let boundedPositions : Finset (Fin 5) :=
    Finset.univ.filter fun i => ∃ f j, S.sector w i = .bounded f j
  have hn : Disjoint (S.outerPositions w) boundedPositions := by
    apply Finset.disjoint_left.mpr
    intro i ho hf
    obtain ⟨o, ho⟩ := (Finset.mem_filter.mp ho).2
    obtain ⟨f, j, hf⟩ := (Finset.mem_filter.mp hf).2
    rw [ho] at hf
    contradiction
  have heq : S.gapPositions w = S.outerPositions w ∪ boundedPositions := by
    ext i
    cases h : S.sector w i with
    | triangle => simp [gapPositions, outerPositions, boundedPositions, h]
    | outer o => simp [gapPositions, outerPositions, boundedPositions, h]
    | bounded f j => simp [gapPositions, outerPositions, boundedPositions, h]
  have hFaces : (Finset.univ : Finset F).biUnion (fun f => S.facePositions f w) =
      boundedPositions := by
    ext i
    simp [facePositions, boundedPositions]
  have hDisjoint : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint
      (fun f => S.facePositions f w) := by
    intro f _ g _ hfg
    apply Finset.disjoint_left.mpr
    intro i hf hg
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hg).2
    rw [hj] at hk
    exact hfg (by cases hk; rfl)
  rw [heq, Finset.card_union_of_disjoint hn, ← hFaces, Finset.card_biUnion hDisjoint]

omit [Fintype F] in
theorem outer_slots :
    (∑ w ∈ C.deepFives, (S.outerPositions w).card) ≤
      (Finset.univ.filter fun i => C.visit i ∉ C.exposed).card := by
  classical
  let slots := C.deepFives.sigma (fun w => S.outerPositions w)
  have existsAddress (s : Σ _ : V, Fin 5) (hs : s ∈ slots) :
      ∃ o, S.sector s.1 s.2 = .outer o := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
  let address (s : Σ _ : V, Fin 5) : Option O :=
    if hs : s ∈ slots then some (Classical.choose (existsAddress s hs)) else none
  let target : Finset O := Finset.univ.filter fun i => C.visit i ∉ C.exposed
  have hinj : (slots : Set (Σ _ : V, Fin 5)).InjOn address := by
    intro s hs t ht h
    change s ∈ slots at hs
    change t ∈ slots at ht
    have hst : Classical.choose (existsAddress s hs) = Classical.choose (existsAddress t ht) := by
      simpa [address, hs, ht] using h
    have hs' := Classical.choose_spec (existsAddress s hs)
    have ht' := Classical.choose_spec (existsAddress t ht)
    rw [hst] at hs'
    obtain ⟨h₁, h₂⟩ := S.uniqueGap s.1 t.1 s.2 t.2 (Finset.mem_sigma.mp hs).1
      (Finset.mem_sigma.mp ht).1 (by simp [hs']) (hs'.trans ht'.symm)
    exact Sigma.ext h₁ (heq_of_eq h₂)
  have hmap : (slots : Set (Σ _ : V, Fin 5)).MapsTo address (target.map ⟨some, Option.some_injective _⟩) := by
    intro s hs
    change s ∈ slots at hs
    have hs' := Classical.choose_spec (existsAddress s hs)
    have hv := S.outerVertex s.1 s.2 _ hs'
    have hc := (mem_deepFives_iff.mp (Finset.mem_sigma.mp hs).1).2
    apply Finset.mem_map.mpr
    refine ⟨Classical.choose (existsAddress s hs), ?_, by simp [address, hs]⟩
    simp [target, DiscCounts.exposed, hv, hc]
  have h := Finset.card_le_card_of_injOn address hmap hinj
  simpa [slots, target] using h

omit [Fintype O] [Fintype F] in
/-- Pay only for corners whose vertex is a deep five. Repeated boundary
vertices are allowed on faces longer than four. -/
theorem bounded_slots (f : F) :
    (∑ w ∈ C.deepFives, (S.facePositions f w).card) ≤
      (Finset.univ.filter fun j => S.boundary f j ∈ C.deepFives).card := by
  classical
  let slots := C.deepFives.sigma (fun w => S.facePositions f w)
  have existsAddress (s : Σ _ : V, Fin 5) (hs : s ∈ slots) :
      ∃ j, S.sector s.1 s.2 = .bounded f j :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
  let address (s : Σ _ : V, Fin 5) : Option (Fin (C.length f)) :=
    if hs : s ∈ slots then some (Classical.choose (existsAddress s hs)) else none
  let target : Finset (Fin (C.length f)) :=
    Finset.univ.filter fun j => S.boundary f j ∈ C.deepFives
  have hinj : (slots : Set (Σ _ : V, Fin 5)).InjOn address := by
    intro s hs t ht h
    change s ∈ slots at hs
    change t ∈ slots at ht
    have hst : Classical.choose (existsAddress s hs) = Classical.choose (existsAddress t ht) := by
      simpa [address, hs, ht] using h
    have hs' := Classical.choose_spec (existsAddress s hs)
    have ht' := Classical.choose_spec (existsAddress t ht)
    rw [hst] at hs'
    obtain ⟨h₁, h₂⟩ := S.uniqueGap s.1 t.1 s.2 t.2 (Finset.mem_sigma.mp hs).1
      (Finset.mem_sigma.mp ht).1 (by simp [hs']) (hs'.trans ht'.symm)
    exact Sigma.ext h₁ (heq_of_eq h₂)
  have hmap : (slots : Set (Σ _ : V, Fin 5)).MapsTo address (target.map ⟨some, Option.some_injective _⟩) := by
    intro s hs
    change s ∈ slots at hs
    have hs' := Classical.choose_spec (existsAddress s hs)
    have hv := S.boundedVertex s.1 s.2 f _ hs'
    apply Finset.mem_map.mpr
    refine ⟨Classical.choose (existsAddress s hs), ?_, by simp [address, hs]⟩
    simpa [target, hv] using (Finset.mem_sigma.mp hs).1
  have h := Finset.card_le_card_of_injOn address hmap hinj
  simpa [slots, target] using h

omit [Fintype O] [Fintype F] in
theorem bounded_slots_le_length (f : F) :
    (∑ w ∈ C.deepFives, (S.facePositions f w).card) ≤ C.length f :=
  (S.bounded_slots f).trans (Finset.card_filter_le _ _ |>.trans_eq (by simp))

omit [Fintype O] [Fintype F] in
theorem quadrilateral_slots (G : InteriorGraph C) (f : F) (hlen : C.length f = 4) :
    (∑ w ∈ C.deepFives, (S.facePositions f w).card) ≤ 3 := by
  classical
  let j : Fin 4 ≃ Fin (C.length f) := finCongr hlen.symm
  let b : Fin 4 → V := fun i => S.boundary f (j i)
  have injective : Function.Injective b := (S.simpleFour f hlen).comp j.injective
  have adj (i : Fin 4) : b (i + 1) ∈ C.neighbors (b i) := by
    have he : j (i + 1) = advance (j i) := by
      apply Fin.ext
      simp [j, advance, Fin.val_add, hlen]
    simpa only [b, he] using S.adjacentCorners f (j i)
  have notAll : ∃ i, b i ∉ C.deepFives := by
    by_contra! hall
    have dist {i k : Fin 4} (h : i ≠ k) : b i ≠ b k := fun he => h (injective he)
    exact G.noFour (b 0) (b 1) (b 2) (b 3) (dist (by decide)) (dist (by decide))
      (dist (by decide)) (dist (by decide)) (dist (by decide)) (dist (by decide))
      (adj 0) (adj 1) (adj 2) (adj 3)
      (mem_deepFives_iff.mp (hall 0)).1 (mem_deepFives_iff.mp (hall 1)).1
      (mem_deepFives_iff.mp (hall 2)).1 (mem_deepFives_iff.mp (hall 3)).1
  obtain ⟨i, hi⟩ := notAll
  have hsubset : (Finset.univ.filter fun j => S.boundary f j ∈ C.deepFives) ⊆
      Finset.univ.erase (j i) := by
    intro k hk
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact hi (Finset.mem_filter.mp hk).2
  exact (S.bounded_slots f).trans ((Finset.card_le_card hsubset).trans (by simp [hlen]))

end SectorIncidence

end FiveMinus.Discharge
