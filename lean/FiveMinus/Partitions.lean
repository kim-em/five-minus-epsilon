module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! A two-bit encoding of noncrossing partitions of a labelled rim. -/

namespace FiveMinus

/-- The blocks of a noncrossing partition cannot alternate around the rim. -/
def NoncrossingPartition (k : ℕ) :=
  {p : Setoid (Fin k) // ∀ ⦃a b c d⦄,
    a < b → b < c → c < d → p.r a c → p.r b d → p.r a b}

namespace NoncrossingPartition

variable {k : ℕ}

/-- At each position, record whether its block has an earlier and a later member. -/
noncomputable def code (p : NoncrossingPartition k) : Fin k → Bool × Bool := by
  classical
  exact fun i => (decide (∃ j, j < i ∧ p.val.r j i), decide (∃ j, i < j ∧ p.val.r i j))

/-- An earlier member of a block has a largest possible position. -/
private theorem exists_previous (p : NoncrossingPartition k) {i : Fin k}
    (h : ∃ j, j < i ∧ p.val.r j i) :
    ∃ a, a < i ∧ p.val.r a i ∧ ∀ j, j < i → p.val.r j i → j ≤ a := by
  classical
  let s := Finset.univ.filter (fun j => j < i ∧ p.val.r j i)
  obtain ⟨j, hj⟩ := h
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image id ⟨j, by simpa [s] using hj⟩
  have ha' : a < i ∧ p.val.r a i := by simpa [s] using ha
  exact ⟨a, ha'.1, ha'.2, fun j' hj' hj'p => hmax j' (by simp [s, hj', hj'p])⟩

/-- At a position where two partitions agree on all earlier pairs, their largest
previous members agree if the outgoing bits also agree. This lemma shows one
of the two inequalities. -/
private theorem previous_le {p q : NoncrossingPartition k} {a b i : Fin k}
    (hprior : ∀ j l, j < l → l < i → (p.val.r j l ↔ q.val.r j l))
    (hlater : ∀ j, (∃ l, j < l ∧ p.val.r j l) ↔ (∃ l, j < l ∧ q.val.r j l))
    (hbi : b < i) (hpa : p.val.r a i) (hqb : q.val.r b i)
    (hmaxp : ∀ j, j < i → p.val.r j i → j ≤ a)
    (hmaxq : ∀ j, j < i → q.val.r j i → j ≤ b) : b ≤ a := by
  apply le_of_not_gt
  intro hab
  obtain ⟨c, hbc, hpc⟩ := (hlater b).mpr ⟨i, hbi, hqb⟩
  have hic : i ≤ c := by
    apply le_of_not_gt
    intro hci
    have hqc := (hprior b c hbc hci).mp hpc
    have hqci := q.val.iseqv.trans (q.val.iseqv.symm hqc) hqb
    exact (not_le_of_gt hbc) (hmaxq c hci hqci)
  have hpbi : p.val.r b i := by
    rcases eq_or_lt_of_le hic with rfl | hic
    · exact hpc
    have hpab := p.property hab hbi hic hpa hpc
    exact p.val.iseqv.trans (p.val.iseqv.symm hpab) hpa
  exact (not_le_of_gt hab) (hmaxp b hbi hpbi)

/-- The earlier and later membership bits determine the partition. -/
theorem code_injective : Function.Injective (code (k := k)) := by
  classical
  intro p q hcode
  have hearlier (i : Fin k) :
      (∃ j, j < i ∧ p.val.r j i) ↔ (∃ j, j < i ∧ q.val.r j i) := by
    simpa only [code, decide_eq_decide] using congrArg Prod.fst (congrFun hcode i)
  have hlater (i : Fin k) :
      (∃ j, i < j ∧ p.val.r i j) ↔ (∃ j, i < j ∧ q.val.r i j) := by
    simpa only [code, decide_eq_decide] using congrArg Prod.snd (congrFun hcode i)
  have agree (i : Fin k) : ∀ j, j < i → (p.val.r j i ↔ q.val.r j i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro j hj
      by_cases hp : ∃ l, l < i ∧ p.val.r l i
      · obtain ⟨a, hai, hpa, hmaxp⟩ := exists_previous p hp
        obtain ⟨b, hbi, hqb, hmaxq⟩ := exists_previous q ((hearlier i).mp hp)
        have hprior (l m : Fin k) (hlm : l < m) (hmi : m < i) := ih m hmi l hlm
        have hab : a = b := le_antisymm
          (previous_le (fun l m hlm hmi => (hprior l m hlm hmi).symm)
            (fun l => (hlater l).symm) hai hqb hpa hmaxq hmaxp)
          (previous_le hprior hlater hbi hpa hqb hmaxp hmaxq)
        subst b
        have hpja : p.val.r j i ↔ p.val.r j a :=
          ⟨fun h => p.val.iseqv.trans h (p.val.iseqv.symm hpa), fun h => p.val.iseqv.trans h hpa⟩
        have hqja : q.val.r j i ↔ q.val.r j a :=
          ⟨fun h => q.val.iseqv.trans h (q.val.iseqv.symm hqb), fun h => q.val.iseqv.trans h hqb⟩
        refine hpja.trans (Iff.trans ?_ hqja.symm)
        rcases lt_trichotomy j a with hja | rfl | haj
        · exact hprior j a hja hai
        · exact iff_of_true (p.val.iseqv.refl j) (q.val.iseqv.refl j)
        · exact ⟨fun h => q.val.iseqv.symm ((hprior a j haj hj).mp (p.val.iseqv.symm h)),
            fun h => p.val.iseqv.symm ((hprior a j haj hj).mpr (q.val.iseqv.symm h))⟩
      · exact iff_of_false (fun h => hp ⟨j, hj, h⟩)
          (fun h => hp ((hearlier i).mpr ⟨j, hj, h⟩))
  apply Subtype.ext
  apply Setoid.ext
  intro j i
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact agree i j hji
  · exact iff_of_true (p.val.iseqv.refl j) (q.val.iseqv.refl j)
  · exact ⟨fun h => q.val.iseqv.symm ((agree j i hij).mp (p.val.iseqv.symm h)),
      fun h => p.val.iseqv.symm ((agree j i hij).mpr (q.val.iseqv.symm h))⟩

instance : Finite (NoncrossingPartition k) := Finite.of_injective code code_injective

noncomputable instance : Fintype (NoncrossingPartition k) := Fintype.ofFinite _

/-- The number of noncrossing partitions of `k` labelled positions is at most `4^k`. -/
theorem card_le (k : ℕ) : Fintype.card (NoncrossingPartition k) ≤ 4 ^ k := by
  simpa [Fintype.card_fun, Fintype.card_prod] using
    Fintype.card_le_of_injective (code (k := k)) code_injective

end NoncrossingPartition
end FiveMinus
