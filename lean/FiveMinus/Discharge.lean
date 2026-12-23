module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The finite counting and discharging in the proof of the area bound.
The local constraints on a plane critical disc enter as hypotheses. -/

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped BigOperators Classical

/-- The excess above degree six. -/
def surplus (degree : ℕ) : ℕ := degree - 6

theorem sum_degrees {V : Type*} (vertices : Finset V) (degree : V → ℕ)
    (minimum : ∀ v ∈ vertices, 5 ≤ degree v) :
    (∑ v ∈ vertices, degree v) + (vertices.filter fun v => degree v = 5).card =
      6 * vertices.card + ∑ v ∈ vertices, surplus (degree v) := by
  classical
  rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm 6,
    ← Finset.sum_const_nat (s := vertices) (f := fun _ => 6) (by simp),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have h := minimum v hv
  by_cases hfive : degree v = 5
  · simp [hfive, surplus]
  · simp only [hfive, ↓reduceIte, add_zero, surplus]
    omega

/-- Count both endpoints of every interior edge and one endpoint of every
rim contact. The endpoint data are indexed by interior edges. -/
theorem handshake_from_incidence {E V : Type*} [Fintype E] [Fintype V]
    (endpoints : E → Finset V) (degree contacts : V → ℕ)
    (edgeSize : ∀ e, (endpoints e).card = 2)
    (incidentDegree : ∀ v, degree v =
      (Finset.univ.filter fun e => v ∈ endpoints e).card + contacts v) :
    (∑ v, degree v) = 2 * Fintype.card E + ∑ v, contacts v := by
  classical
  have hEdge (e : E) : (∑ v, if v ∈ endpoints e then (1 : ℕ) else 0) = 2 := by
    rw [← Finset.card_filter]
    have hfilter : (Finset.univ.filter fun v => v ∈ endpoints e) = endpoints e := by simp
    rw [hfilter, edgeSize]
  calc
    _ = (∑ v, ∑ e, if v ∈ endpoints e then (1 : ℕ) else 0) + ∑ v, contacts v := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [incidentDegree v, Finset.card_filter]
    _ = _ := by
      rw [Finset.sum_comm (f := fun v e => if v ∈ endpoints e then (1 : ℕ) else 0)]
      simp [hEdge, mul_comm]

/-- The first equality for `d` uses the interior edge count. The second uses the
degree sum and the number of rim contacts. The five vertices are partitioned
by their contact count, and the exposed vertices by degree. -/
theorem degree_identity {c l B delta H S N d t F₀ F₁ Q : ℝ}
    (edgeCount : d = t - 3 * c - l - delta)
    (degreeCount : 2 * d = t + S - (F₀ + F₁ + Q))
    (exposedCount : B = F₁ + Q + H) :
    d + 0.8 * N = 3 * c + (l - B + delta + H + S + 0.8 * N) - F₀ := by
  linarith

/-- The bounded face pays per gap corner. A quadrilateral can have at most
three such corners by the four-five exclusion. -/
theorem bounded_face_budget {length gaps : ℕ} (hl : 4 ≤ length)
    (hg : gaps ≤ length) (hfour : length = 4 → gaps ≤ 3) :
    0.54 * (gaps : ℝ) ≤ 0.97 * ((length : ℝ) - 3 + 0.8) := by
  by_cases h : length = 4
  · subst length
    have hg' : (gaps : ℝ) ≤ 3 := by exact_mod_cast hfour rfl
    linarith
  · have hl' : (5 : ℝ) ≤ length := by exact_mod_cast (show 5 ≤ length by omega)
    have hg' : (gaps : ℝ) ≤ length := by exact_mod_cast hg
    linarith

theorem bounded_face_budgets {F : Type*} (faces : Finset F) (length gaps : F → ℕ)
    (hl : ∀ f ∈ faces, 4 ≤ length f)
    (hg : ∀ f ∈ faces, gaps f ≤ length f)
    (hfour : ∀ f ∈ faces, length f = 4 → gaps f ≤ 3) :
    0.54 * (∑ f ∈ faces, (gaps f : ℝ)) ≤
      0.97 * ((∑ f ∈ faces, ((length f : ℝ) - 3)) + 0.8 * faces.card) := by
  calc
    _ ≤ ∑ f ∈ faces, 0.97 * ((length f : ℝ) - 3 + 0.8) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun f h => bounded_face_budget (hl f h) (hg f h) (hfour f h)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_comm (faces.card : ℝ)]

/-- An ordinary recipient costs at most 0.235. Each exceptional recipient
costs 0.47. The disjoint triples of interior neighbours bound the number of
exceptional recipients, and the packing in an unexposed seven bounds its
ordinary recipients. -/
theorem vertex_budget {degree ordinary exceptional : ℕ} {exposed : Bool}
    (minimum : 5 ≤ degree)
    (noLow : degree ≤ 6 → ordinary + exceptional = 0)
    (total : ordinary + exceptional ≤ degree)
    (interior : exposed = true → ordinary + exceptional ≤ degree - 1)
    (triples : exposed = true → 3 * exceptional ≤ degree - 1)
    (noExceptional : exposed = false → exceptional = 0)
    (seven : exposed = false → degree = 7 → ordinary ≤ 4) :
    0.235 * (ordinary : ℝ) + 0.47 * (exceptional : ℝ) ≤
      0.97 * ((if exposed then 1 else 0) + (surplus degree : ℝ)) := by
  by_cases hlow : degree ≤ 6
  · have ho : ordinary = 0 := by have := noLow hlow; omega
    have he : exceptional = 0 := by have := noLow hlow; omega
    cases exposed <;> simp [ho, he] <;> positivity
  have hs : (surplus degree : ℝ) = (degree : ℝ) - 6 := by
    unfold surplus
    exact_mod_cast Nat.cast_sub (show 6 ≤ degree by omega) (R := ℝ)
  rw [hs]
  cases exposed
  · have he := noExceptional rfl
    simp only [Bool.false_eq_true, ↓reduceIte, he, Nat.cast_zero, mul_zero, add_zero, zero_add]
    by_cases h : degree = 7
    · have ho : (ordinary : ℝ) ≤ 4 := by exact_mod_cast seven rfl h
      subst degree
      norm_num
      linarith
    · have hd : (8 : ℝ) ≤ degree := by exact_mod_cast (show 8 ≤ degree by omega)
      have ho : (ordinary : ℝ) ≤ degree := by
        exact_mod_cast (show ordinary ≤ degree by omega)
      linarith
  · simp only [↓reduceIte]
    by_cases h : degree = 7
    · have ht : ordinary + exceptional ≤ 6 := by simpa [h] using interior rfl
      have hp : exceptional ≤ 2 := by have := triples rfl; omega
      have ht' : (ordinary : ℝ) + exceptional ≤ 6 := by exact_mod_cast ht
      have hp' : (exceptional : ℝ) ≤ 2 := by exact_mod_cast hp
      subst degree
      norm_num
      linarith
    · have hd : (8 : ℝ) ≤ degree := by exact_mod_cast (show 8 ≤ degree by omega)
      have ht : ordinary + exceptional + 1 ≤ degree := by have := interior rfl; omega
      have hp : 3 * exceptional + 1 ≤ degree := by have := triples rfl; omega
      have ht' : (ordinary : ℝ) + exceptional + 1 ≤ degree := by exact_mod_cast ht
      have hp' : 3 * (exceptional : ℝ) + 1 ≤ degree := by exact_mod_cast hp
      linarith

/-- Each window of three consecutive positions contains at most two recipients.
Counting over all windows counts every recipient three times. -/
theorem no_three_consecutive_bound {O : Type*} [Fintype O] (next : Equiv.Perm O)
    (recipients : Finset O)
    (separated : ∀ i ∈ recipients, next i ∈ recipients → next (next i) ∉ recipients) :
    3 * recipients.card ≤ 2 * Fintype.card O := by
  classical
  let indicator := fun i => if i ∈ recipients then (1 : ℕ) else 0
  have hind : (∑ i, indicator i) = recipients.card := by
    unfold indicator
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun i => i ∈ recipients) = recipients := by simp
    simp [hfilter]
  have hwindow : ∀ i, indicator i + indicator (next i) + indicator (next (next i)) ≤ 2 := by
    intro i
    by_cases h₀ : i ∈ recipients <;> by_cases h₁ : next i ∈ recipients <;>
      by_cases h₂ : next (next i) ∈ recipients <;> simp [indicator, h₀, h₁, h₂]
    exact separated i h₀ h₁ h₂
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset O)) fun i _ => hwindow i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp next (fun i => indicator (next i)), Equiv.sum_comp next indicator, hind,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  norm_num at hs
  omega

/-- At a seven, ruling out three consecutive recipients leaves at most four. -/
theorem seven_recipients {O : Type*} [Fintype O] (next : Equiv.Perm O)
    (recipients : Finset O) (seven : Fintype.card O = 7)
    (separated : ∀ i ∈ recipients, next i ∈ recipients → next (next i) ∉ recipients) :
    recipients.card ≤ 4 := by
  have h := no_three_consecutive_bound next recipients separated
  omega

/-- Every exceptional recipient uses three distinct interior neighbours.
The triples assigned to different recipients are disjoint. -/
theorem disjoint_triples_bound {V W : Type*} [DecidableEq W]
    (recipients : Finset V) (interior : Finset W) (triple : V → Finset W)
    (inside : ∀ v ∈ recipients, triple v ⊆ interior)
    (size : ∀ v ∈ recipients, (triple v).card = 3)
    (disjoint : (recipients : Set V).PairwiseDisjoint triple) :
    3 * recipients.card ≤ interior.card := by
  have h : recipients.biUnion triple ⊆ interior := by
    intro w hw
    obtain ⟨v, hv, htriple⟩ := Finset.mem_biUnion.mp hw
    exact inside v hv htriple
  have hcard := Finset.card_le_card h
  rw [Finset.card_biUnion disjoint, Finset.sum_const_nat size, mul_comm] at hcard
  exact hcard

/-- With five complete positions, propagation by cyclic distance two forces
all positions to be fives as soon as any one is a five. -/
theorem no_gap_neighbor_fives (five : Fin 5 → Prop)
    (propagate : ∀ i, five (i + 2) → five i)
    (fourCycle : ¬ (five 0 ∧ five 1 ∧ five 2)) :
    ∀ i, ¬ five i := by
  have h₀ := propagate 0
  have h₁ := propagate 1
  have h₂ := propagate 2
  have h₃ := propagate 3
  have h₄ := propagate 4
  change five 2 → five 0 at h₀
  change five 3 → five 1 at h₁
  change five 4 → five 2 at h₂
  change five 0 → five 3 at h₃
  change five 1 → five 4 at h₄
  intro i
  fin_cases i <;> tauto

/-- When the gap is between positions zero and one, the complete positions are
two, three, and four. The fives at positions two and four occur together.
In their absence positions zero and one cannot be fives either. -/
theorem one_gap_neighbor_fives (five : Fin 5 → Prop)
    (propagate : ∀ i, i ≠ 0 → i ≠ 1 → (five (i + 2) ∨ five (i + 3)) → five i) :
    (five 2 ∧ five 4) ∨ (¬ five 0 ∧ ¬ five 1 ∧ ¬ five 2 ∧ ¬ five 4) := by
  have h₂ := propagate 2 (by decide) (by decide)
  have h₄ := propagate 4 (by decide) (by decide)
  change (five 4 ∨ five 0) → five 2 at h₂
  change (five 1 ∨ five 2) → five 4 at h₄
  tauto

/-- The contribution of a deep five's gaps and complete positions, in the four
configurations supplied by the local splitting and four-five lemmas. -/
theorem recipient_budget {gaps ordinaryNoGap ordinaryOneGap exceptional : ℕ}
    (configuration :
      2 ≤ gaps ∨ (gaps = 0 ∧ 5 ≤ ordinaryNoGap) ∨
        (gaps = 1 ∧ 2 ≤ ordinaryOneGap) ∨ (gaps = 1 ∧ 1 ≤ exceptional)) :
    1.01 ≤ 0.54 * (gaps : ℝ) + 0.202 * (ordinaryNoGap : ℝ) +
      0.235 * (ordinaryOneGap : ℝ) + 0.47 * (exceptional : ℝ) := by
  rcases configuration with h | ⟨h, h₀⟩ | ⟨h, h₁⟩ | ⟨h, h₂⟩
  · have hg : (2 : ℝ) ≤ gaps := by exact_mod_cast h
    have h₀ : (0 : ℝ) ≤ ordinaryNoGap := Nat.cast_nonneg _
    have h₁ : (0 : ℝ) ≤ ordinaryOneGap := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ exceptional := Nat.cast_nonneg _
    linarith
  · have ho : (5 : ℝ) ≤ ordinaryNoGap := by exact_mod_cast h₀
    have h₁ : (0 : ℝ) ≤ ordinaryOneGap := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ exceptional := Nat.cast_nonneg _
    simp [h]
    linarith
  · have ho : (2 : ℝ) ≤ ordinaryOneGap := by exact_mod_cast h₁
    have h₀ : (0 : ℝ) ≤ ordinaryNoGap := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ exceptional := Nat.cast_nonneg _
    simp [h]
    linarith
  · have he : (1 : ℝ) ≤ exceptional := by exact_mod_cast h₂
    have h₀ : (0 : ℝ) ≤ ordinaryNoGap := Nat.cast_nonneg _
    have h₁ : (0 : ℝ) ≤ ordinaryOneGap := Nat.cast_nonneg _
    simp [h]
    linarith

/-- Counting each transfer once at its source and once at its target. -/
theorem discharge_sum {V P : Type*} (deepFives : Finset V) (payers : Finset P)
    (payment : P → V → ℝ) (budget : P → ℝ) {X : ℝ}
    (received : ∀ v ∈ deepFives, 1.01 ≤ ∑ p ∈ payers, payment p v)
    (paid : ∀ p ∈ payers, ∑ v ∈ deepFives, payment p v ≤ budget p)
    (capacity : ∑ p ∈ payers, budget p ≤ 0.97 * X) :
    1.01 * (deepFives.card : ℝ) ≤ 0.97 * X := by
  calc
    _ = ∑ _v ∈ deepFives, (1.01 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ v ∈ deepFives, ∑ p ∈ payers, payment p v := Finset.sum_le_sum received
    _ = ∑ p ∈ payers, ∑ v ∈ deepFives, payment p v := Finset.sum_comm
    _ ≤ ∑ p ∈ payers, budget p := Finset.sum_le_sum paid
    _ ≤ _ := capacity

section OuterWalk

variable {O V : Type*} [Fintype O]

/-- The vertices seen on the outer walks, indexed by their visits. -/
def outerVertices (visit : O → V) : Finset V := Finset.univ.image visit

/-- A vertex with at least two visits on the outer walks. -/
def repeatedVertices (visit : O → V) : Finset V :=
  (outerVertices visit).filter fun v => 2 ≤ (Finset.univ.filter fun i => visit i = v).card

/-- Every visited vertex accounts for one visit, and every repeated vertex
accounts for at least one extra visit. -/
theorem outer_card_add_repeated_le (visit : O → V) :
    (outerVertices visit).card + (repeatedVertices visit).card ≤ Fintype.card O := by
  classical
  rw [repeatedVertices, Finset.card_filter, Finset.card_eq_sum_ones (outerVertices visit),
    ← Finset.sum_add_distrib, ← Finset.card_univ,
    Finset.card_eq_sum_card_image visit]
  apply Finset.sum_le_sum
  intro v hv
  by_cases h : 2 ≤ (Finset.univ.filter fun i => visit i = v).card
  · simpa only [ite_eq_left h] using h
  · simp only [ite_eq_right h, add_zero]
    apply Finset.one_le_card.mpr
    rcases Finset.mem_image.mp hv with ⟨i, -, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- The cost of the deep outer sectors is bounded by the visits not needed to
account for distinct exposed vertices. -/
theorem unexposed_visits_le (visit : O → V) (exposed : Finset V)
    (covered : exposed ⊆ outerVertices visit) :
    (Finset.univ.filter fun i => visit i ∉ exposed).card ≤ Fintype.card O - exposed.card := by
  classical
  have hgood : exposed.card ≤ (Finset.univ.filter fun i => visit i ∈ exposed).card := by
    apply Finset.card_le_card_of_surjOn visit
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (covered hv)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hv⟩, hi⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset O)) (p := fun i => visit i ∈ exposed)
  rw [Finset.card_univ] at hpartition
  omega

/-- The incompatible contact counts used when both neighbours on the outer
walk are single-contact fives. The two splitting applications give the two
inequalities in the hypotheses. -/
theorem single_contact_conflict {c₁ c₃ : ℕ} (h₁ : c₁ = 1)
    (firstSplit : 5 ≤ c₁ + c₃) (secondSplit : c₃ = 2) : False := by omega

/-- Each single-contact five has a repeated visit, meets a nontriangular
bounded face, or has a visit next to a visit at a vertex outside this class. -/
theorem single_contact_bound (visit : O → V) (next : Equiv.Perm O)
    (exposed singles nontriangular : Finset V)
    (covered : exposed ⊆ outerVertices visit) (singleExposed : singles ⊆ exposed)
    (localExclusion : ∀ i, visit i ∈ singles → visit i ∉ repeatedVertices visit →
      visit i ∉ nontriangular → visit (next i) ∈ singles →
      visit (next.symm i) ∈ singles → False) :
    singles.card ≤ (Fintype.card O - exposed.card) +
      2 * ((Fintype.card O - exposed.card) + (exposed.card - singles.card)) + nontriangular.card := by
  classical
  let bad := Finset.univ.filter fun i => visit i ∉ singles
  let before := bad.image fun i => visit (next.symm i)
  let after := bad.image fun i => visit (next i)
  have hcover : singles ⊆ (repeatedVertices visit ∪ nontriangular) ∪ (before ∪ after) := by
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (covered (singleExposed hv))
    subst v
    by_cases hrepeat : visit i ∈ repeatedVertices visit
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hrepeat)
    by_cases hface : visit i ∈ nontriangular
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hface)
    apply Finset.mem_union_right
    by_cases hnext : visit (next i) ∈ singles
    · have hprev : visit (next.symm i) ∉ singles := localExclusion i hv hrepeat hface hnext
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨next.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩, ?_⟩
      rw [Equiv.apply_symm_apply]
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨next i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
  have hgood : singles.card ≤ (Finset.univ.filter fun i => visit i ∈ singles).card := by
    apply Finset.card_le_card_of_surjOn visit
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (covered (singleExposed hv))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hv⟩, hi⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset O)) (p := fun i => visit i ∈ singles)
  change _ + bad.card = _ at hpartition
  rw [Finset.card_univ] at hpartition
  have hrepeat := outer_card_add_repeated_le visit
  have hB := Finset.card_le_card covered
  have hF₁ := Finset.card_le_card singleExposed
  have hbefore : before.card ≤ bad.card := Finset.card_image_le
  have hafter : after.card ≤ bad.card := Finset.card_image_le
  have hu := Finset.card_union_le (repeatedVertices visit) nontriangular
  have hv := Finset.card_union_le before after
  have hw := Finset.card_union_le (repeatedVertices visit ∪ nontriangular) (before ∪ after)
  have h := Finset.card_le_card hcover
  omega

end OuterWalk

/-- A bounded face of length at least four contributes at most four times
its length excess to the count of incident vertices. -/
theorem nontriangular_vertices_bound {F V : Type*} (faces : Finset F) (length : F → ℕ)
    (corners : F → Finset V) (minLength : ∀ f ∈ faces, 4 ≤ length f)
    (cornerCount : ∀ f ∈ faces, (corners f).card ≤ length f) :
    (faces.biUnion corners).card ≤ 4 * ∑ f ∈ faces, (length f - 3) := by
  classical
  apply Finset.card_biUnion_le.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hlength := minLength f hf
  have hcorners := cornerCount f hf
  omega

/-- Every degree strictly above six contributes at least one unit of surplus. -/
theorem high_vertices_le_surplus {V : Type*} (vertices : Finset V) (degree : V → ℕ) :
    (vertices.filter fun v => 6 < degree v).card ≤ ∑ v ∈ vertices, surplus (degree v) := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : 6 < degree v
  · simp only [ite_eq_left h, surplus]
    omega
  · simp [h]

/-- Rim contacts of the one-contact fives contribute at least one each, and
contacts of the multiple-contact fives contribute at least two each. -/
theorem contact_count {V : Type*} [DecidableEq V] (vertices singles multiple : Finset V)
    (contact : V → ℕ) (singleVertex : singles ⊆ vertices) (multiVertex : multiple ⊆ vertices)
    (one : ∀ v ∈ singles, contact v = 1) (many : ∀ v ∈ multiple, 2 ≤ contact v) :
    singles.card + 2 * multiple.card ≤ ∑ v ∈ vertices, contact v := by
  classical
  have hd : Disjoint singles multiple := by
    apply Finset.disjoint_left.mpr
    intro v hv₁ hv₂
    have := one v hv₁
    have := many v hv₂
    omega
  have hs : (∑ v ∈ singles, contact v) = singles.card := by simp [Finset.sum_congr rfl one]
  have hm : 2 * multiple.card ≤ ∑ v ∈ multiple, contact v := by
    rw [mul_comm 2, ← Finset.sum_const_nat (s := multiple) (f := fun _ => 2) (by simp)]
    exact Finset.sum_le_sum many
  calc
    _ ≤ (∑ v ∈ singles, contact v) + ∑ v ∈ multiple, contact v := by omega
    _ = ∑ v ∈ singles ∪ multiple, contact v := (Finset.sum_union hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.union_subset singleVertex multiVertex)

/-- The marked vertices are covered by the fives, high-degree vertices, outer
vertices, and nontriangular face incidences. Among the exposed vertices only
the ones outside the fives need an extra count. -/
theorem marked_vertices_bound {V : Type*} [DecidableEq V]
    (marked fives high exposed outer nontriangular : Finset V)
    (exposedOuter : exposed ⊆ outer)
    (cover : marked ⊆ ((fives ∪ high) ∪ (exposed ∪ outer)) ∪ nontriangular) :
    marked.card ≤ fives.card + high.card + (exposed \ fives).card +
      (outer.card - exposed.card) + nontriangular.card := by
  classical
  have hcover : marked ⊆ ((fives ∪ high) ∪ ((exposed \ fives) ∪ (outer \ exposed))) ∪
      nontriangular := by
    intro v hv
    have h := cover hv
    simp only [Finset.mem_union, Finset.mem_sdiff] at h ⊢
    by_cases hf : v ∈ fives
    · tauto
    by_cases he : v ∈ exposed
    · tauto
    · tauto
  have h₀ := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le fives high
  have h₂ := Finset.card_union_le (exposed \ fives) (outer \ exposed)
  have h₃ := Finset.card_union_le (fives ∪ high) ((exposed \ fives) ∪ (outer \ exposed))
  have h₄ := Finset.card_union_le ((fives ∪ high) ∪ ((exposed \ fives) ∪ (outer \ exposed)))
    nontriangular
  have h₅ := Finset.card_sdiff_of_subset exposedOuter
  omega

theorem marked_degrees_bound {V : Type*} (vertices marked : Finset V) (degree : V → ℕ)
    (within : marked ⊆ vertices) :
    (∑ v ∈ marked, degree v) ≤ 6 * marked.card + ∑ v ∈ vertices, surplus (degree v) := by
  calc
    _ ≤ ∑ v ∈ marked, (6 + surplus (degree v)) := by
      apply Finset.sum_le_sum
      intro v _
      unfold surplus
      omega
    _ = 6 * marked.card + ∑ v ∈ marked, surplus (degree v) := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (m := 6) (by simp), mul_comm marked.card]
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum_of_subset within) _

/-- The radius-two count charges the first step to the total marked degree.
Each new vertex in that first step has degree at most six. -/
theorem radius_two_count {V : Type*} [DecidableEq V] (vertices marked : Finset V)
    (neighbors : V → Finset V) (degree : V → ℕ)
    (neighborCount : ∀ v, (neighbors v).card ≤ degree v)
    (unmarked : ∀ v ∉ marked, degree v ≤ 6)
    (radius : vertices ⊆
      (marked ∪ (marked.biUnion neighbors \ marked)) ∪
        (marked.biUnion neighbors \ marked).biUnion neighbors) :
    vertices.card ≤ marked.card + 7 * ∑ v ∈ marked, degree v := by
  let fringe := marked.biUnion neighbors \ marked
  have hfringe : fringe.card ≤ ∑ v ∈ marked, degree v :=
    (Finset.card_le_card Finset.sdiff_subset).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => neighborCount v))
  have hsecond : (fringe.biUnion neighbors).card ≤ 6 * fringe.card := by
    apply Finset.card_biUnion_le.trans
    rw [mul_comm 6, ← Finset.sum_const_nat (s := fringe) (f := fun _ => 6) (by simp)]
    exact Finset.sum_le_sum fun v hv =>
      (neighborCount v).trans (unmarked v (Finset.mem_sdiff.mp hv).2)
  have h₁ := Finset.card_le_card radius
  have h₂ := Finset.card_union_le (marked ∪ fringe) (fringe.biUnion neighbors)
  have h₃ := Finset.card_union_le marked fringe
  change vertices.card ≤ ((marked ∪ fringe) ∪ fringe.biUnion neighbors).card at h₁
  omega

/-- Equations (3) and (4), the bounds for contacts and marks, and the radius-two
count imply the area estimate with the exact constants in the proof. The
counting inequalities come from the finset lemmas above. -/
theorem area_bound_of_counts
    {c l B delta H S N d t F₀ F₁ Q marked markedDegree m : ℝ}
    (component : 1 ≤ c)
    (outer : B ≤ l) (nontriangular : 0 ≤ delta) (exposedHigh : 0 ≤ H)
    (excess : 0 ≤ S) (longFaces : 0 ≤ N)
    (edgeCount : d = t - 3 * c - l - delta)
    (degreeCount : 2 * d = t + S - (F₀ + F₁ + Q))
    (exposedCount : B = F₁ + Q + H)
    (charge : 1.01 * F₀ ≤ 0.97 * (l - B + delta + H + S + 0.8 * N))
    (contacts : F₁ + 2 * Q ≤ t)
    (singleContacts : F₁ ≤ (l - B) + 2 * (l - B + H + Q) + 4 * delta)
    (markCount : marked ≤ F₀ + F₁ + Q + S + H + (l - B) + 4 * delta)
    (markDegrees : markedDegree ≤ 6 * marked + S)
    (radius : m ≤ marked + 7 * markedDegree) :
    2.9 + (1 / 10 ^ 8) * m ≤ d + 0.8 * N := by
  let D := d + 0.8 * N
  let X := l - B + delta + H + S + 0.8 * N
  change 2.9 + (1 / 10 ^ 8) * m ≤ D
  change 1.01 * F₀ ≤ 0.97 * X at charge
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hD : D = 3 * c + X - F₀ := degree_identity edgeCount degreeCount exposedCount
  have h₄ : 3 * c + 0.03 * X ≤ D := by linarith
  have hd : 3 ≤ D := by linarith
  have hx : X ≤ 34 * D := by linarith
  have hf₀ : F₀ ≤ X := by linarith
  have hq : Q ≤ 36 * D := by dsimp [D] at *; linarith
  have hf₁ : F₁ ≤ 800 * D := by dsimp [X] at *; linarith
  have hm : marked ≤ 1200 * D := by dsimp [X] at *; linarith
  have hs : S ≤ X := by dsimp [X]; linarith
  have hmd : markedDegree ≤ 7300 * D := by linarith
  have harea : m ≤ 60000 * D := by linarith
  norm_num
  linarith


/-- Finite incidence data for the count. `V` indexes the interior vertices,
`O` the outer walk visits, and `F` the nontriangular bounded faces of the
interior graph. Degrees include rim contacts. -/
structure DiscCounts (V O F : Type*) where
  degree : V → ℕ
  contact : V → ℕ
  visit : O → V
  next : Equiv.Perm O
  length : F → ℕ
  corners : F → Finset V
  neighbors : V → Finset V
  components : ℕ
  interiorEdges : ℕ
  longFaces : ℕ

namespace DiscCounts

variable {V O F : Type*} [Fintype V] [Fintype O] [Fintype F] (C : DiscCounts V O F)

def fives : Finset V := Finset.univ.filter fun v => C.degree v = 5
def deepFives : Finset V := C.fives.filter fun v => C.contact v = 0
def singleFives : Finset V := C.fives.filter fun v => C.contact v = 1
def multipleFives : Finset V := C.fives.filter fun v => 2 ≤ C.contact v
def high : Finset V := Finset.univ.filter fun v => 6 < C.degree v
def exposed : Finset V := Finset.univ.filter fun v => 0 < C.contact v
def outer : Finset V := outerVertices C.visit
def nontriangular : Finset V := Finset.univ.biUnion C.corners
def marked : Finset V := ((C.fives ∪ C.high) ∪ (C.exposed ∪ C.outer)) ∪ C.nontriangular

def delta : ℕ := ∑ f, (C.length f - 3)
def excess : ℕ := ∑ v, surplus (C.degree v)
def totalContact : ℕ := ∑ v, C.contact v

def d : ℝ := (C.interiorEdges : ℝ) + C.totalContact - 3 * Fintype.card V
def D : ℝ := C.d + 0.8 * C.longFaces
def X : ℝ := (Fintype.card O : ℝ) - C.exposed.card + C.delta +
  (C.exposed \ C.fives).card + C.excess + 0.8 * C.longFaces

omit [Fintype O] [Fintype F] in
theorem fives_partition :
    C.fives.card = C.deepFives.card + C.singleFives.card + C.multipleFives.card := by
  classical
  have h : C.fives = (C.deepFives ∪ C.singleFives) ∪ C.multipleFives := by
    ext v
    simp only [deepFives, singleFives, multipleFives, Finset.mem_union, Finset.mem_filter]
    by_cases hf : v ∈ C.fives <;> simp [hf]
    omega
  have hds : Disjoint C.deepFives C.singleFives := by
    apply Finset.disjoint_left.mpr
    intro v hd hs
    simp only [deepFives, singleFives, Finset.mem_filter] at hd hs
    omega
  have hsm : Disjoint (C.deepFives ∪ C.singleFives) C.multipleFives := by
    apply Finset.disjoint_left.mpr
    intro v hds hm
    simp only [deepFives, singleFives, multipleFives, Finset.mem_union,
      Finset.mem_filter] at hds hm
    omega
  conv_lhs => rw [h]
  rw [Finset.card_union_of_disjoint hsm, Finset.card_union_of_disjoint hds]

omit [Fintype O] [Fintype F] in
theorem exposed_partition :
    C.exposed.card = C.singleFives.card + C.multipleFives.card + (C.exposed \ C.fives).card := by
  classical
  have h : C.exposed = (C.singleFives ∪ C.multipleFives) ∪ (C.exposed \ C.fives) := by
    ext v
    simp only [exposed, singleFives, multipleFives, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hf : v ∈ C.fives <;> simp [hf]
    omega
  have hsm : Disjoint C.singleFives C.multipleFives := by
    apply Finset.disjoint_left.mpr
    intro v hs hm
    simp only [singleFives, multipleFives, Finset.mem_filter] at hs hm
    omega
  have he : Disjoint (C.singleFives ∪ C.multipleFives) (C.exposed \ C.fives) := by
    apply Finset.disjoint_left.mpr
    intro v hsm he
    simp only [singleFives, multipleFives, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff] at hsm he
    tauto
  conv_lhs => rw [h]
  rw [Finset.card_union_of_disjoint he, Finset.card_union_of_disjoint hsm]

/-- The quantitative incidence theorem. The edge and degree identities are
the Euler and incidence inputs. The geometric arguments must supply the deep
five charge, the local exclusion at single-contact fives, and the radius-two
cover by marks. -/
theorem area_bound
    (component : 1 ≤ C.components)
    (minimum : ∀ v, 5 ≤ C.degree v)
    (euler : (C.interiorEdges : ℝ) =
      3 * Fintype.card V - 3 * C.components - Fintype.card O - C.delta)
    (handshake : (∑ v, (C.degree v : ℝ)) = 2 * (C.interiorEdges : ℝ) + C.totalContact)
    (exposedOuter : C.exposed ⊆ C.outer)
    (minLength : ∀ f, 4 ≤ C.length f)
    (cornerCount : ∀ f, (C.corners f).card ≤ C.length f)
    (charge : 1.01 * (C.deepFives.card : ℝ) ≤ 0.97 * C.X)
    (localExclusion : ∀ i, C.visit i ∈ C.singleFives →
      C.visit i ∉ repeatedVertices C.visit → C.visit i ∉ C.nontriangular →
      C.visit (C.next i) ∈ C.singleFives → C.visit (C.next.symm i) ∈ C.singleFives → False)
    (neighborCount : ∀ v, (C.neighbors v).card ≤ C.degree v)
    (radius : (Finset.univ : Finset V) ⊆
      (C.marked ∪ (C.marked.biUnion C.neighbors \ C.marked)) ∪
        (C.marked.biUnion C.neighbors \ C.marked).biUnion C.neighbors) :
    2.9 + (1 / 10 ^ 8) * Fintype.card V ≤ C.D := by
  classical
  have houter : C.outer.card ≤ Fintype.card O := by
    exact (Finset.card_image_le (s := Finset.univ)).trans_eq Finset.card_univ
  have hB : C.exposed.card ≤ Fintype.card O := (Finset.card_le_card exposedOuter).trans houter
  have hsingleExposed : C.singleFives ⊆ C.exposed := by
    intro v hv
    simp only [singleFives, Finset.mem_filter] at hv
    simp [exposed, hv.2]
  have hsingleB := Finset.card_le_card hsingleExposed
  have hmulti := contact_count Finset.univ C.singleFives C.multipleFives C.contact
    (Finset.subset_univ _) (Finset.subset_univ _)
    (fun _ hv => (Finset.mem_filter.mp hv).2) (fun _ hv => (Finset.mem_filter.mp hv).2)
  have hnt : C.nontriangular.card ≤ 4 * C.delta :=
    nontriangular_vertices_bound Finset.univ C.length C.corners
      (fun f _ => minLength f) (fun f _ => cornerCount f)
  have hsingle := single_contact_bound C.visit C.next C.exposed C.singleFives C.nontriangular
    exposedOuter hsingleExposed localExclusion
  have hsingle' : C.singleFives.card + C.exposed.card ≤
      Fintype.card O + 2 * (Fintype.card O + C.multipleFives.card +
        (C.exposed \ C.fives).card - C.exposed.card) + 4 * C.delta := by
    have h := C.exposed_partition
    omega
  have hmark := marked_vertices_bound C.marked C.fives C.high C.exposed C.outer C.nontriangular
    exposedOuter (Finset.Subset.rfl)
  have hhigh : C.high.card ≤ C.excess := high_vertices_le_surplus Finset.univ C.degree
  have hmark' : C.marked.card + C.exposed.card ≤ C.deepFives.card + C.singleFives.card +
      C.multipleFives.card + C.excess + (C.exposed \ C.fives).card +
        Fintype.card O + 4 * C.delta := by
    have hfive := C.fives_partition
    have hsub := Finset.card_le_card exposedOuter
    omega
  have hmarkDegrees := marked_degrees_bound Finset.univ C.marked C.degree (Finset.subset_univ _)
  have hunmarked : ∀ v ∉ C.marked, C.degree v ≤ 6 := by
    intro v hv
    simp only [marked, high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hv
    exact hv.1.1.2
  have hradius := radius_two_count Finset.univ C.marked C.neighbors C.degree
    neighborCount hunmarked radius
  have hdegrees := sum_degrees Finset.univ C.degree (fun v _ => minimum v)
  have hdegrees' : (∑ v, (C.degree v : ℝ)) + C.fives.card =
      6 * Fintype.card V + (C.excess : ℝ) := by
    exact_mod_cast hdegrees
  have hfives' : (C.fives.card : ℝ) = C.deepFives.card + C.singleFives.card +
      C.multipleFives.card := by exact_mod_cast C.fives_partition
  have hB' : (C.exposed.card : ℝ) ≤ Fintype.card O := by exact_mod_cast hB
  have hcnt' : (C.singleFives.card : ℝ) + 2 * C.multipleFives.card ≤ C.totalContact := by
    exact_mod_cast hmulti
  have hsingle'' : (C.singleFives.card : ℝ) ≤
      ((Fintype.card O : ℝ) - C.exposed.card) +
        2 * ((Fintype.card O : ℝ) - C.exposed.card + (C.exposed \ C.fives).card +
          C.multipleFives.card) + 4 * C.delta := by
    have htmp : C.exposed.card ≤ Fintype.card O + C.multipleFives.card +
        (C.exposed \ C.fives).card := by omega
    have hreal : (C.singleFives.card : ℝ) + C.exposed.card ≤ Fintype.card O +
        2 * ((Fintype.card O : ℝ) + C.multipleFives.card + (C.exposed \ C.fives).card -
          C.exposed.card) + 4 * C.delta := by
      exact_mod_cast hsingle'
    linarith
  have hmark'' : (C.marked.card : ℝ) + C.exposed.card ≤ C.deepFives.card +
      C.singleFives.card + C.multipleFives.card + C.excess +
        (C.exposed \ C.fives).card + Fintype.card O + 4 * C.delta := by exact_mod_cast hmark'
  unfold D
  apply area_bound_of_counts (c := C.components) (l := Fintype.card O) (B := C.exposed.card)
    (delta := C.delta) (H := (C.exposed \ C.fives).card) (S := C.excess)
    (t := C.totalContact) (F₀ := C.deepFives.card) (F₁ := C.singleFives.card)
    (Q := C.multipleFives.card) (marked := C.marked.card)
    (markedDegree := ∑ v ∈ C.marked, (C.degree v : ℝ))
  · exact_mod_cast component
  · exact hB'
  · positivity
  · positivity
  · positivity
  · positivity
  · unfold d
    linarith
  · unfold d
    linarith
  · exact_mod_cast C.exposed_partition
  · exact charge
  · exact hcnt'
  · exact hsingle''
  · linarith
  · exact_mod_cast hmarkDegrees
  · rw [Finset.card_univ] at hradius
    exact_mod_cast hradius


/-- A transfer can originate in an outer sector, a bounded face, or a vertex.
Summing the transfer bounds yields the charge inequality in equation (4). -/
theorem charge_of_transfers
    (outerPay : V → ℝ) (facePay : F → V → ℝ) (vertexPay : V → V → ℝ)
    (minLength : ∀ f, 4 ≤ C.length f) (boundedFaces : Fintype.card F ≤ C.longFaces)
    (received : ∀ w ∈ C.deepFives,
      1.01 ≤ outerPay w + (∑ f, facePay f w) + ∑ v, vertexPay v w)
    (outerBound : ∑ w ∈ C.deepFives, outerPay w ≤
      0.54 * ((Fintype.card O : ℝ) - C.exposed.card))
    (outerNonneg : (C.exposed.card : ℝ) ≤ Fintype.card O)
    (faceBound : ∀ f, ∑ w ∈ C.deepFives, facePay f w ≤
      0.97 * ((C.length f : ℝ) - 3 + 0.8))
    (vertexBound : ∀ v, ∑ w ∈ C.deepFives, vertexPay v w ≤
      0.97 * ((if v ∈ C.exposed \ C.fives then 1 else 0) + (surplus (C.degree v) : ℝ))) :
    1.01 * (C.deepFives.card : ℝ) ≤ 0.97 * C.X := by
  classical
  have hr :
      1.01 * (C.deepFives.card : ℝ) ≤
        (∑ w ∈ C.deepFives, outerPay w) + (∑ f, ∑ w ∈ C.deepFives, facePay f w) +
          ∑ v, ∑ w ∈ C.deepFives, vertexPay v w := by
    calc
      _ = ∑ _ ∈ C.deepFives, (1.01 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ w ∈ C.deepFives, (outerPay w + (∑ f, facePay f w) + ∑ v, vertexPay v w) :=
        Finset.sum_le_sum received
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun w f => facePay f w),
          Finset.sum_comm (f := fun w v => vertexPay v w)]
  have hfaces :
      (∑ f, ∑ w ∈ C.deepFives, facePay f w) ≤ 0.97 * (C.delta + 0.8 * C.longFaces) := by
    have hd : (∑ f, ((C.length f : ℝ) - 3)) = (C.delta : ℝ) := by
      unfold delta
      push_cast only [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [Nat.cast_sub ((by decide : 3 ≤ 4).trans (minLength f))]
      norm_num
    have hF : (Fintype.card F : ℝ) ≤ C.longFaces := by exact_mod_cast boundedFaces
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset F)) fun f _ => faceBound f
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, hd] at h
    linarith
  have hvertices :
      (∑ v, ∑ w ∈ C.deepFives, vertexPay v w) ≤
        0.97 * ((C.exposed \ C.fives).card + C.excess) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ => vertexBound v
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter] at h
    have hfilter : (Finset.univ.filter fun v => v ∈ C.exposed \ C.fives) =
        C.exposed \ C.fives := by
      ext v
      simp
    rw [hfilter] at h
    simpa [excess] using h
  unfold X
  linarith

/-- Local incidence conditions for the transfer rule. The splitting lemma and
the exclusion of four fives account for `recipient`, `fourCorners`, and the
restrictions on paying vertices. -/
structure LocalCharges where
  outerGaps : V → ℕ
  boundedGaps : F → V → ℕ
  noGap : V → V → ℕ
  oneGap : V → V → ℕ
  exceptional : V → V → ℕ
  outerSlots : (∑ w ∈ C.deepFives, outerGaps w) ≤
    (Finset.univ.filter fun i => C.visit i ∉ C.exposed).card
  boundedSlots : ∀ f, (∑ w ∈ C.deepFives, boundedGaps f w) ≤ C.length f
  fourCorners : ∀ f, C.length f = 4 → (∑ w ∈ C.deepFives, boundedGaps f w) ≤ 3
  recipient : ∀ w ∈ C.deepFives,
    2 ≤ outerGaps w + (∑ f, boundedGaps f w) ∨
      (outerGaps w + (∑ f, boundedGaps f w) = 0 ∧ 5 ≤ (∑ v, noGap v w)) ∨
      (outerGaps w + (∑ f, boundedGaps f w) = 1 ∧ 2 ≤ (∑ v, oneGap v w)) ∨
      (outerGaps w + (∑ f, boundedGaps f w) = 1 ∧ 1 ≤ (∑ v, exceptional v w))
  payerSlots : ∀ v, (∑ w ∈ C.deepFives, (noGap v w + oneGap v w + exceptional v w)) ≤ C.degree v
  noLow : ∀ v, C.degree v ≤ 6 →
    (∑ w ∈ C.deepFives, (noGap v w + oneGap v w + exceptional v w)) = 0
  interiorSlots : ∀ v ∈ C.exposed \ C.fives,
    (∑ w ∈ C.deepFives, (noGap v w + oneGap v w + exceptional v w)) ≤ C.degree v - 1
  triples : ∀ v ∈ C.exposed \ C.fives,
    3 * (∑ w ∈ C.deepFives, exceptional v w) ≤ C.degree v - 1
  noExceptional : ∀ v ∉ C.exposed \ C.fives, (∑ w ∈ C.deepFives, exceptional v w) = 0
  seven : ∀ v ∉ C.exposed \ C.fives, C.degree v = 7 →
    (∑ w ∈ C.deepFives, (noGap v w + oneGap v w)) ≤ 4

theorem LocalCharges.charge (P : C.LocalCharges)
    (minimum : ∀ v, 5 ≤ C.degree v)
    (exposedOuter : C.exposed ⊆ C.outer)
    (minLength : ∀ f, 4 ≤ C.length f)
    (boundedFaces : Fintype.card F ≤ C.longFaces) :
    1.01 * (C.deepFives.card : ℝ) ≤ 0.97 * C.X := by
  classical
  have hB := (Finset.card_le_card exposedOuter).trans
    ((Finset.card_image_le (s := Finset.univ)).trans_eq Finset.card_univ)
  apply C.charge_of_transfers
    (fun w => 0.54 * P.outerGaps w)
    (fun f w => 0.54 * P.boundedGaps f w)
    (fun v w => 0.202 * P.noGap v w + 0.235 * P.oneGap v w + 0.47 * P.exceptional v w)
    minLength boundedFaces
  · intro w hw
    have h := recipient_budget (P.recipient w hw)
    push_cast at h
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  · have h := P.outerSlots.trans (unexposed_visits_le C.visit C.exposed exposedOuter)
    have h' : (∑ w ∈ C.deepFives, (P.outerGaps w : ℝ)) ≤
        (Fintype.card O : ℝ) - C.exposed.card := by
      have hc : (∑ w ∈ C.deepFives, (P.outerGaps w : ℝ)) ≤
          ((Fintype.card O - C.exposed.card : ℕ) : ℝ) := by exact_mod_cast h
      simpa only [Nat.cast_sub hB] using hc
    rw [← Finset.mul_sum]
    linarith
  · exact_mod_cast hB
  · intro f
    rw [← Finset.mul_sum]
    have h := bounded_face_budget (minLength f) (P.boundedSlots f) (P.fourCorners f)
    push_cast at h
    exact h
  · intro v
    let o := ∑ w ∈ C.deepFives, (P.noGap v w + P.oneGap v w)
    let e := ∑ w ∈ C.deepFives, P.exceptional v w
    have ho : o + e =
        ∑ w ∈ C.deepFives, (P.noGap v w + P.oneGap v w + P.exceptional v w) :=
      (Finset.sum_add_distrib ..).symm
    have h := vertex_budget (degree := C.degree v) (ordinary := o) (exceptional := e)
      (exposed := decide (v ∈ C.exposed \ C.fives)) (minimum v)
      (fun hv => ho.trans (P.noLow v hv)) (ho ▸ P.payerSlots v)
      (fun hv => ho ▸ P.interiorSlots v (of_decide_eq_true hv))
      (fun hv => P.triples v (of_decide_eq_true hv))
      (fun hv => P.noExceptional v (of_decide_eq_false hv))
      (fun hv => P.seven v (of_decide_eq_false hv))
    have hlo : (0 : ℝ) ≤ ∑ w ∈ C.deepFives, (P.noGap v w : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp [o, e] at h
    push_cast [Finset.sum_add_distrib] at h
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    by_cases hv : v ∈ C.exposed \ C.fives
    · simp only [hv, decide_true, ↓reduceIte] at h ⊢
      linarith
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      linarith

/-- The area estimate using the local discharging configurations and the
geometric incidence assumptions for the disc. -/
theorem area_bound_from_local_charges (P : C.LocalCharges)
    (component : 1 ≤ C.components) (minimum : ∀ v, 5 ≤ C.degree v)
    (euler : (C.interiorEdges : ℝ) =
      3 * Fintype.card V - 3 * C.components - Fintype.card O - C.delta)
    (handshake : (∑ v, (C.degree v : ℝ)) = 2 * (C.interiorEdges : ℝ) + C.totalContact)
    (exposedOuter : C.exposed ⊆ C.outer)
    (minLength : ∀ f, 4 ≤ C.length f) (boundedFaces : Fintype.card F ≤ C.longFaces)
    (cornerCount : ∀ f, (C.corners f).card ≤ C.length f)
    (localExclusion : ∀ i, C.visit i ∈ C.singleFives →
      C.visit i ∉ repeatedVertices C.visit → C.visit i ∉ C.nontriangular →
      C.visit (C.next i) ∈ C.singleFives → C.visit (C.next.symm i) ∈ C.singleFives → False)
    (neighborCount : ∀ v, (C.neighbors v).card ≤ C.degree v)
    (radius : (Finset.univ : Finset V) ⊆
      (C.marked ∪ (C.marked.biUnion C.neighbors \ C.marked)) ∪
        (C.marked.biUnion C.neighbors \ C.marked).biUnion C.neighbors) :
    2.9 + (1 / 10 ^ 8) * Fintype.card V ≤ C.D :=
  C.area_bound component minimum euler handshake exposedOuter minLength cornerCount
    (P.charge C minimum exposedOuter minLength boundedFaces) localExclusion neighborCount radius

end DiscCounts
end FiveMinus.Discharge
