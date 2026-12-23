module

public import FiveMinus.FlatCertificateIdentity

@[expose] public section

/-! Equality forests and their complements as legal flat tests of order zero. -/

noncomputable section
namespace FiveMinus.Certificate
open Finset
open scoped Classical

variable {K : SimpleGraph Rim}

private theorem successive_unique (i : RimIndex K) {a b c : Rim}
    (hb : i.successive a b) (hc : i.successive a c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact (hc.2.2 b hb.1 h hb.2.1).elim
  · exact h
  · exact (hb.2.2 c hc.1 h hc.2.1).elim

private def comparison (i : RimIndex K) (a : Rim) : Option Chord :=
  if h : ∃ b, i.successive a b then some ⟨a, h.choose, true⟩ else none

private def comparisons (i : RimIndex K) : List Chord :=
  (List.finRange 14).filterMap (comparison i)

private theorem comparisons_length (i : RimIndex K) : (comparisons i).length ≤ 14 := by
  simpa [comparisons] using List.length_filterMap_le (comparison i) (List.finRange 14)

private theorem mem_comparisons (i : RimIndex K) (c : Chord) :
    c ∈ comparisons i ↔ i.successive c.left c.right ∧ c.equal = true := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp h
    unfold comparison at ha
    split at ha
    next hb =>
      have hc := Option.some.inj ha
      rw [← hc]
      exact ⟨hb.choose_spec, rfl⟩
    next => contradiction
  · rintro ⟨h, hc⟩
    apply List.mem_filterMap.mpr
    refine ⟨c.left, List.mem_finRange _, ?_⟩
    have hex : ∃ b, i.successive c.left b := ⟨c.right, h⟩
    unfold comparison
    rw [dite_eq_left hex, successive_unique i hex.choose_spec h]
    cases c
    simp_all

private def chordOnly (cs : List Chord) : Test := ⟨1, [], cs⟩

private theorem chordOnly_valid (cs : List Chord) (hlen : cs.length ≤ 14)
    (hn : ∀ c ∈ cs, c.left < c.right) (hc : ∀ c ∈ cs, ∀ d ∈ cs, c.crosses d = false) :
    (chordOnly cs).valid = true := by
  simp only [chordOnly, Test.valid, List.length_nil, zero_add, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.all_nil, and_true, Bool.not_eq_true', bne_iff_ne]
  exact ⟨hlen, fun c h => ⟨(hn c h).ne, hc c h⟩⟩

private theorem comparisons_noncrossing (i : RimIndex K) {c d : Chord}
    (hc : c ∈ comparisons i) (hd : d ∈ comparisons i) : c.crosses d = false := by
  have hc' := ((mem_comparisons i c).mp hc).1
  have hd' := ((mem_comparisons i d).mp hd).1
  unfold Chord.crosses
  rw [min_eq_left hc'.1.le, max_eq_right hc'.1.le, min_eq_left hd'.1.le, max_eq_right hd'.1.le,
    decide_eq_false_iff_not]
  rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩)
  · exact i.chords h₁ h₂ h₃ (.inl hc') (.inl hd')
  · exact i.chords h₁ h₂ h₃ (.inl hd') (.inl hc')

private theorem comparisons_holds (i : RimIndex K) (c : Pattern) :
    (comparisons i).all (Chord.holds c) = true ↔ i.agrees c := by
  rw [List.all_eq_true]
  constructor
  · intro h
    apply i.generates
    intro a b hab
    rcases hab with hab | hab
    · have he := h ⟨a,b,true⟩ ((mem_comparisons i _).mpr ⟨hab, rfl⟩)
      simpa [Chord.holds] using he
    · have he := h ⟨b,a,true⟩ ((mem_comparisons i _).mpr ⟨hab, rfl⟩)
      exact (show c b = c a by simpa [Chord.holds] using he).symm
  · intro h q hq
    obtain ⟨hnext, heq⟩ := (mem_comparisons i q).mp hq
    simp [Chord.holds, heq, h _ _ hnext.2.1]

/-- A single equality forest with weight one. -/
@[no_expose] def basisTest (i : RimIndex K) : Test := chordOnly (comparisons i)

theorem basisTest_valid (i : RimIndex K) : (basisTest i).valid = true :=
  chordOnly_valid _ (comparisons_length i) (fun c h => ((mem_comparisons i c).mp h).1.1)
    (fun _ h _ h' => comparisons_noncrossing i h h')

theorem basisTest_column (i : RimIndex K) : testColumn K (basisTest i) = Pi.single i 1 := by
  apply eq_of_pattern_reads
  intro p hp
  obtain ⟨j, hj⟩ := hp
  have hp' : Respects K (Setoid.ker p) := hj.symm ▸ j.property
  rw [testColumn, map_smul, smul_eq_mul,
    (basisTest i).read_projectedVector (basisTest_valid i) hp', readRim_single]
  change ((if (comparisons i).all (Chord.holds p) then (1 : ℤ) else 0 : ℤ) : ℝ) =
    if i.agrees p then 1 else 0
  by_cases h : i.agrees p
  · simp [h, (comparisons_holds i p).mpr h]
  · simp [h, show (comparisons i).all (Chord.holds p) ≠ true from fun he => h ((comparisons_holds i p).mp he)]

private def firstFailure : List Chord → List (List Chord)
  | [] => []
  | c :: cs => [{ c with equal := !c.equal }] :: (firstFailure cs).map (c :: ·)

private theorem firstFailure_length {cs qs : List Chord} (h : qs ∈ firstFailure cs) :
    qs.length ≤ cs.length := by
  induction cs generalizing qs with
  | nil => simp [firstFailure] at h
  | cons c cs ih =>
    simp only [firstFailure, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨ws, hw, rfl⟩
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih hw)

private theorem firstFailure_ends {cs qs : List Chord} (h : qs ∈ firstFailure cs) {c : Chord}
    (hc : c ∈ qs) : ∃ d ∈ cs, c.left = d.left ∧ c.right = d.right := by
  induction cs generalizing qs c with
  | nil => simp [firstFailure] at h
  | cons d cs ih =>
    simp only [firstFailure, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨ws, hw, rfl⟩
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨d, .head _, rfl, rfl⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨_, .head _, rfl, rfl⟩
      · obtain ⟨e, he, hl, hr⟩ := ih hw hc
        exact ⟨e, .tail _ he, hl, hr⟩

private theorem chord_neg_holds (p : Pattern) (c : Chord) :
    ({c with equal := !c.equal} : Chord).holds p = !(c.holds p) := by
  unfold Chord.holds
  cases c.equal <;> cases (decide (p c.left = p c.right)) <;> rfl

private theorem firstFailure_sum (p : Pattern) (cs : List Chord) :
    ((firstFailure cs).map (fun qs => if qs.all (Chord.holds p) then (1 : ℤ) else 0)).sum =
      if cs.all (Chord.holds p) then 0 else 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [firstFailure, List.map_cons, List.sum_cons, List.map_map, List.all_cons,
      List.all_nil, Bool.and_true, chord_neg_holds, Function.comp_def]
    by_cases hc : c.holds p = true
    · simpa [hc] using (show
        ((firstFailure cs).map (fun qs => if qs.all (Chord.holds p) then (1 : ℤ) else 0)).sum =
          if cs.all (Chord.holds p) then 0 else 1 from ih)
    · have he : c.holds p = false := Bool.not_eq_true _ |>.mp hc
      simp [he]

/-- Stop at the first absent comparison in the equality forest. -/
@[no_expose] def complementTests (i : RimIndex K) : List Test :=
  (firstFailure (comparisons i)).map chordOnly

theorem complementTests_valid (i : RimIndex K) (t : Test) (h : t ∈ complementTests i) :
    t.valid = true := by
  obtain ⟨qs, hq, rfl⟩ := List.mem_map.mp h
  apply chordOnly_valid qs ((firstFailure_length hq).trans (comparisons_length i))
  · intro c hc
    obtain ⟨d, hd, hl, hr⟩ := firstFailure_ends hq hc
    rw [hl, hr]
    exact ((mem_comparisons i d).mp hd).1.1
  · intro c hc d hd
    obtain ⟨x, hx, hl, hr⟩ := firstFailure_ends hq hc
    obtain ⟨y, hy, hl', hr'⟩ := firstFailure_ends hq hd
    simpa [Chord.crosses, hl, hr, hl', hr'] using comparisons_noncrossing i hx hy

theorem complementTests_column (i : RimIndex K) :
    ((complementTests i).map (testColumn K)).sum =
      Pi.single (discrete K) 1 - Pi.single i 1 := by
  apply eq_of_pattern_reads
  intro p hp
  obtain ⟨j, hj⟩ := hp
  have hp' : Respects K (Setoid.ker p) := hj.symm ▸ j.property
  rw [read_test_sum _ (complementTests_valid i) p hp', map_sub, read_discreteBasis, readRim_single]
  have hs : ((firstFailure (comparisons i)).map (fun q => (chordOnly q).eval p)).sum =
      if (comparisons i).all (Chord.holds p) then 0 else 1 := by
    simpa [chordOnly, Test.eval] using firstFailure_sum p (comparisons i)
  have hsc := congrArg (Int.cast : ℤ → ℝ) hs
  simp only [complementTests, Int.cast_list_sum, List.map_map, Function.comp_def] at hsc ⊢
  rw [hsc]
  by_cases h : i.agrees p
  · simp [h, (comparisons_holds i p).mpr h]
  · simp [h, show (comparisons i).all (Chord.holds p) ≠ true from fun he => h ((comparisons_holds i p).mp he)]

end FiveMinus.Certificate
