module

public import FiveMinus.FlatInsertion
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Count the flat tests with prescribed rim names, including formal evaluation at five. -/

noncomputable section
namespace FiveMinus
open Finset Polynomial
open scoped Classical

variable {Q : Type*}

/-- Continue a fixed equality pattern from palettes of unbounded size to five. -/
theorem Filling.read_projectedVector_of_counts {k l : ℕ} {V : Type*} [Finite V]
    (t : Filling (Fin k) V) (H : SimpleGraph (Fin k)) (hnc : t.NoCrossing) (hfit : t.Fits l)
    {c : Fin k → Q} (hc : Respects H (Setoid.ker c)) (P : ℝ[X])
    (h : ∀ (q : ℕ) (d : Fin k → Fin q), Setoid.ker d = Setoid.ker c →
      (t.count d : ℝ) = P.eval (q : ℝ)) :
    readRim H c (t.projectedVector H) = P.eval 5 := by
  let w := t.word H hnc hfit
  let R : ℝ[X] := ∑ i, C ((w.sign i : ℤ) : ℝ) * if (w.index i).agrees c then X ^ w.degree i else 0
  have heval (x : ℝ) : R.eval x = w.atRim c x := by
    unfold R Word.atRim
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro i _
    by_cases hi : (w.index i).agrees c <;> simp [hi]
  have hRP : R = P := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun m : ℕ => ((m + k : ℕ) : ℝ)) := by
      intro a b eq
      have : a + k = b + k := Nat.cast_injective eq
      omega
    apply Set.infinite_of_injective_forall_mem hinj
    intro m
    let q := m + k
    obtain ⟨d, hd⟩ := realise_kernel (Setoid.ker c) (q := q) (by unfold q; omega)
    have hd' : Respects H (Setoid.ker d) := hd.symm ▸ hc
    have hrel (i : RimIndex H) : i.agrees c ↔ i.agrees d := by
      change (i.val.val ≤ Setoid.ker c) ↔ i.val.val ≤ Setoid.ker d
      rw [hd]
    change R.eval (q : ℝ) = P.eval (q : ℝ)
    rw [heval, Word.atRim]
    simp_rw [hrel]
    change w.atRim d (q : ℝ) = P.eval (q : ℝ)
    rw [← show (Nat.card (Fin q) : ℝ) = (q : ℝ) by rw [Nat.card_fin],
      t.word_count hnc hfit hd', Nat.card_fin]
    exact h q d hd
  rw [t.projectedVector_eq_word H hnc hfit, Word.read_five]
  exact (heval 5).symm.trans (congrArg (Polynomial.eval 5) hRP)

namespace Certificate

def Test.Accepts (t : Test) (p : Rim → Q) : Prop :=
  ∀ c ∈ t.chords, (p c.left = p c.right) ↔ c.equal = true

private theorem Test.allows_insertion (t : Test) (p : Rim → Q) (f : Rim ⊕ Fin t.order → Q) :
    t.insertion.fill.Allows p f ↔
      (∀ i, f (Sum.inl i) = p i) ∧ t.Accepts p ∧
        ∀ i ∈ t.spokes, ∀ j : Fin t.order, f (Sum.inr j) ≠ p i := by
  constructor
  · rintro ⟨⟨hr, he⟩, hn⟩
    change ∀ i, f (Sum.inl i) = p i at hr
    refine ⟨hr, ?_, ?_⟩
    · intro c hc
      constructor
      · intro hp
        cases hec : c.equal
        · exact (hn c.pair (t.mem_insertion_neqs.mpr (.inl ⟨c, hc, hec, rfl⟩))
            (by simpa [Chord.pair, hr] using hp)).elim
        · rfl
      · intro hec
        have hdiag := he c.pair (t.mem_insertion_eqs.mpr ⟨c, hc, hec, rfl⟩)
        simpa [Chord.pair, hr] using hdiag
    · intro i hi j hj
      exact hn _ (t.mem_insertion_neqs.mpr (.inr ⟨i, hi, j, rfl⟩)) (by
        simpa using (hr i).trans hj.symm)
  · rintro ⟨hr, ha, hs⟩
    refine ⟨⟨hr, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨c, hc, hce, rfl⟩ := t.mem_insertion_eqs.mp he
      simpa [Chord.pair, hr] using (ha c hc).mpr hce
    · intro e he
      rcases t.mem_insertion_neqs.mp he with ⟨c, hc, hce, rfl⟩ | ⟨i, hi, j, rfl⟩
      · simpa [Chord.pair, hr, hce] using (ha c hc).not.mpr (by simp [hce])
      · simpa [hr i, ne_comm] using hs i hi j

def Test.allowedColours (t : Test) (p : Rim → Q) := (t.spokes.toFinset.image p)

private theorem Test.avoidsColours (t : Test) (p : Rim → Q) (x : Q) :
    x ∉ t.allowedColours p ↔ ∀ i ∈ t.spokes, x ≠ p i := by
  unfold allowedColours
  simp only [mem_image, List.mem_toFinset, not_exists, not_and, ne_eq]
  exact ⟨fun h i hi hxi => h i hi hxi.symm, fun h i hi hix => h i hi hix.symm⟩

private def Test.paletteEquiv (t : Test) (p : Rim → Q) (h : t.Accepts p) :
    {f : Rim ⊕ Fin t.order → Q // t.insertion.fill.Allows p f} ≃
      (Fin t.order → {x : Q // x ∉ t.allowedColours p}) where
  toFun f j := ⟨f.val (.inr j), (t.avoidsColours _ _).mpr
    (fun i hi => ((t.allows_insertion p f).mp f.property).2.2 i hi j)⟩
  invFun g := ⟨Sum.elim p (fun j => (g j).val), (t.allows_insertion p _).mpr
    ⟨fun _ => rfl, h, fun i hi j => (t.avoidsColours p _).mp (g j).property i hi⟩⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext x
    cases x with
    | inl i => exact (((t.allows_insertion p f).mp f.property).1 i).symm
    | inr j => rfl
  right_inv := by intro g; funext j; rfl

theorem Test.insertion_count [Fintype Q] (t : Test) (p : Rim → Q) :
    t.insertion.fill.count p =
      if t.Accepts p then (Fintype.card Q - (t.allowedColours p).card) ^ t.order else 0 := by
  by_cases h : t.Accepts p
  · simp only [h, ite_true, Filling.count]
    rw [Nat.card_congr (t.paletteEquiv p h), Nat.card_fun, Nat.card_fin]
    have hc : Nat.card {x : Q // x ∉ t.allowedColours p} = (t.allowedColours p)ᶜ.card := by
      let e : {x : Q // x ∉ t.allowedColours p} ≃ ((t.allowedColours p)ᶜ : Finset Q) :=
        Equiv.subtypeEquivRight (fun x => (mem_compl).symm)
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hc, card_compl]
  · let _ : IsEmpty {f : Rim ⊕ Fin t.order → Q // t.insertion.fill.Allows p f} :=
      ⟨fun f => h ((t.allows_insertion p f).mp f.property).2.1⟩
    simp [h, Filling.count]

theorem Test.accepts_iff_holds (t : Test) (p : Pattern) :
    t.Accepts p ↔ t.chords.all (Chord.holds p) = true := by
  rw [List.all_eq_true]
  unfold Accepts
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro _
  cases h : c.equal <;> simp [Chord.holds, h]

theorem distinctNames_eq_card (p : Pattern) (ws : List Rim) :
    distinctNames p ws = (ws.toFinset.image p).card := by
  induction ws with
  | nil => simp [distinctNames]
  | cons i ws ih =>
    simp only [distinctNames, List.toFinset_cons, image_insert, ih]
    have hmem : (ws.all (fun j => !decide (p i = p j)) = true) ↔ p i ∉ ws.toFinset.image p := by
      rw [List.all_eq_true]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, mem_image, List.mem_toFinset,
        not_exists, not_and, ne_comm]
    by_cases h : p i ∈ ws.toFinset.image p
    · rw [ite_eq_right (fun e => hmem.mp e h), zero_add, insert_eq_of_mem h]
    · rw [ite_eq_left (hmem.mpr h), card_insert_of_notMem h, Nat.add_comm]

theorem Test.allowedColours_card_eq (t : Test) {Q' : Type*} {p : Rim → Q} {d : Rim → Q'}
    (h : Setoid.ker d = Setoid.ker p) : (t.allowedColours d).card = (t.allowedColours p).card := by
  let e := Function.extend p d (fun _ => d 0)
  have hfactor : d.FactorsThrough p := by
    intro a b hp
    change (Setoid.ker d).r a b
    rw [h]
    exact hp
  have he (i : Rim) : e (p i) = d i := hfactor.extend_apply _ _
  have hmap : (t.allowedColours p).image e = t.allowedColours d := by
    unfold allowedColours
    rw [image_image]
    congr 1
    funext i
    exact he i
  rw [← hmap]
  apply card_image_of_injOn
  rintro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := mem_image.mp (show a ∈ t.allowedColours p from ha)
  obtain ⟨j, _, rfl⟩ := mem_image.mp (show b ∈ t.allowedColours p from hb)
  rw [he, he] at hab
  change (Setoid.ker p).r i j
  rw [← h]
  exact hab

private theorem Test.accepts_ker (t : Test) {Q' : Type*} {p : Rim → Q} {d : Rim → Q'}
    (h : Setoid.ker d = Setoid.ker p) : t.Accepts d ↔ t.Accepts p := by
  unfold Accepts
  simp only [show ∀ a b, d a = d b ↔ p a = p b from fun a b =>
    show (Setoid.ker d).r a b ↔ (Setoid.ker p).r a b by rw [h]]

theorem Test.read_projectedVector (t : Test) (h : t.valid = true) {H : SimpleGraph Rim}
    {p : Pattern} (hp : Respects H (Setoid.ker p)) :
    (t.weight : ℝ) * readRim H p (t.insertion.fill.projectedVector H) = t.eval p := by
  let P : ℝ[X] := if t.Accepts p then (X - C ((t.allowedColours p).card : ℝ)) ^ t.order else 0
  have hread := t.insertion.fill.read_projectedVector_of_counts H (t.insertion_noncrossing h)
    (t.insertion_fits h (le_refl 15)) hp P (by
      intro q d hd
      rw [t.insertion_count, t.accepts_ker hd, t.allowedColours_card_eq hd]
      have hb : (t.allowedColours p).card ≤ q := by
        rw [← t.allowedColours_card_eq hd]
        exact (card_le_univ _).trans_eq (Fintype.card_fin q)
      by_cases ha : t.Accepts p <;>
        simp [P, ha, Nat.cast_sub hb])
  rw [hread]
  by_cases ha : t.Accepts p
  · have hhold := (t.accepts_iff_holds p).mp ha
    have hn : distinctNames p t.spokes = (t.allowedColours p).card := by
      rw [distinctNames_eq_card]
      congr 1
      ext x
      simp only [allowedColours, mem_image]
    by_cases hspokes : t.spokes.isEmpty = true <;>
      simp [P, ha, order, hspokes, Test.eval, hhold, hn, Int.cast_mul, Int.cast_sub]
  · have hhold : t.chords.all (Chord.holds p) ≠ true := fun h => ha ((t.accepts_iff_holds p).mpr h)
    simp [P, ha, Test.eval, hhold]

end Certificate
end FiveMinus
