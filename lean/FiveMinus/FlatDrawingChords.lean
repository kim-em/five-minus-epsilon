module

public import FiveMinus.FlatDrawingSplit
public import FiveMinus.FlatDrawingCore

@[expose] public section

/-! A noncrossing chord system and a cofacial star on the split spine. -/

noncomputable section
namespace FiveMinus
open SimpleGraph Finset Function
open scoped Classical

namespace Book.SplitPoint

variable {D : Type*} [Fintype D] {G : SimpleGraph D} {k : ℕ}
  (L : Layout G) (r : Fin k → D) (p last : Fin k)
  (F : SimpleGraph (Fin k)) (S : Finset (Fin k))

/-- Chords from the pivot ending before the last spoke use its duplicate. -/
def chordEnd (i j : Fin k) : SplitPoint D :=
  if i = p ∧ p < j ∧ j < last then duplicate else old (r i)

omit [Fintype D] in
@[simp] theorem base_chordEnd (i j : Fin k) :
    base (r p) (chordEnd r p last i j) = r i := by
  unfold chordEnd
  split_ifs with h
  · exact congrArg r h.1.symm
  · rfl

omit [Fintype D] in
theorem chordEnd_of_right {i j : Fin k} (h : j < i) : chordEnd r p last i j = old (r i) := by
  unfold chordEnd
  rw [ite_eq_right]
  rintro ⟨rfl, hij, _⟩
  exact h.not_gt hij

theorem old_le_chordEnd (i j : Fin k) :
    coord L (r p) (old (r i)) ≤ coord L (r p) (chordEnd r p last i j) := by
  unfold chordEnd
  split_ifs with h
  · rw [h.1]
    exact ((old_centre L (r p)).trans (centre_duplicate L (r p))).le
  · exact le_rfl

theorem chordEnd_left_antitone {i j t : Fin k} (hij : i < j) (hjt : j ≤ t) :
    coord L (r p) (chordEnd r p last i t) ≤ coord L (r p) (chordEnd r p last i j) := by
  by_cases hi : i = p
  · subst i
    have hpt := hij.trans_le hjt
    by_cases hj : j < last
    · by_cases ht : t < last
      · simp [chordEnd, hj, ht, hij, hpt]
      · simpa [chordEnd, hij, hpt, ht, hj] using
          ((old_centre L (r p)).trans (centre_duplicate L (r p))).le
    · have ht := not_lt_of_ge ((le_of_not_gt hj).trans hjt)
      simp [chordEnd, hj, ht]
  · simp [chordEnd, hi]

private theorem slot_le (hr : Exposed L r) {x y : SplitPoint D} {i j : Fin k}
    (hx : base (r p) x = r i) (hy : base (r p) y = r j)
    (h : coord L (r p) x < coord L (r p) y) : i ≤ j := by
  apply hr.increasing.le_iff_le.mp
  simpa only [Function.comp_apply, hx, hy] using base_le L (r p) h

private theorem slot_lt (hr : Exposed L r) {x y : SplitPoint D} {i j : Fin k}
    (hx : base (r p) x = r i) (hy : base (r p) y = r j)
    (hne : i ≠ j) (h : coord L (r p) x < coord L (r p) y) : i < j :=
  lt_of_le_of_ne (slot_le L r p hr hx hy h) hne

/-- All chords attach to prescribed copies of their endpoints. -/
def chordGraph : SimpleGraph (SplitPoint D) where
  Adj a b := a ≠ b ∧ ∃ i j, F.Adj i j ∧ a = chordEnd r p last i j ∧ b = chordEnd r p last j i
  symm := by
    constructor
    rintro a b ⟨hab, i, j, hij, rfl, rfl⟩
    exact ⟨hab.symm, j, i, hij.symm, rfl, rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The centre has the indicated spokes to the original spine slots. -/
def spokesGraph : SimpleGraph (SplitPoint D) where
  Adj a b := ∃ s ∈ S, (a = centre ∧ b = old (r s)) ∨ (a = old (r s) ∧ b = centre)
  symm := by
    constructor
    rintro a b ⟨s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨s, hs, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨s, hs, .inl ⟨rfl, rfl⟩⟩
  loopless := by
    constructor
    rintro a ⟨s, _, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> simp [centre, old] at h

def addedGraph : SimpleGraph (SplitPoint D) :=
  chordGraph r p last F ⊔ spokesGraph r S

omit [Fintype D] in
theorem addedGraph_slots {a b : SplitPoint D} (h : (addedGraph r p last F S).Adj a b) :
    ∃ i j, base (r p) a = r i ∧ base (r p) b = r j := by
  rcases h with ⟨_, i, j, _, rfl, rfl⟩ | ⟨s, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨i, j, base_chordEnd r p last i j, base_chordEnd r p last j i⟩
  · exact ⟨p, s, rfl, rfl⟩
  · exact ⟨s, p, rfl, rfl⟩

private theorem chord_uncrossed (hr : Exposed L r) (hF : Chords F) {i j u v : Fin k}
    (hij : F.Adj i j) (huv : F.Adj u v)
    (h₁ : coord L (r p) (chordEnd r p last i j) < coord L (r p) (chordEnd r p last u v))
    (h₂ : coord L (r p) (chordEnd r p last u v) < coord L (r p) (chordEnd r p last j i))
    (h₃ : coord L (r p) (chordEnd r p last j i) < coord L (r p) (chordEnd r p last v u)) : False := by
  have hij' := slot_lt L r p hr (base_chordEnd r p last i j) (base_chordEnd r p last j i)
    hij.ne (h₁.trans h₂)
  have huv' := slot_lt L r p hr (base_chordEnd r p last u v) (base_chordEnd r p last v u)
    huv.ne (h₂.trans h₃)
  have hjv := slot_le L r p hr (base_chordEnd r p last j i) (base_chordEnd r p last v u) h₃
  have hiu : i ≠ u := by
    rintro rfl
    exact (chordEnd_left_antitone L r p last hij' hjv).not_gt h₁
  have huj : u ≠ j := by
    rintro rfl
    rw [chordEnd_of_right r p last hij'] at h₂
    exact (old_le_chordEnd L r p last u v).not_gt h₂
  have hjv' : j ≠ v := by
    rintro rfl
    rw [chordEnd_of_right r p last hij', chordEnd_of_right r p last huv'] at h₃
    exact (lt_irrefl _ h₃)
  exact hF
    (slot_lt L r p hr (base_chordEnd r p last i j) (base_chordEnd r p last u v) hiu h₁)
    (slot_lt L r p hr (base_chordEnd r p last u v) (base_chordEnd r p last j i) huj h₂)
    (lt_of_le_of_ne hjv hjv') hij huv

private theorem no_between_old_centre {x : SplitPoint D}
    (hx : coord L (r p) (old (r p)) < coord L (r p) x)
    (hy : coord L (r p) x < coord L (r p) centre) : False := by
  have h := centre_only_between L (r p) hx (hy.trans (centre_duplicate L (r p)))
  rw [h] at hy
  exact lt_irrefl _ hy

private theorem chord_before_spoke (hr : Exposed L r) (hS : StarCompatible F S)
    (hp : p ∈ S) (hmax : ∀ s ∈ S, s ≤ last) {i j s : Fin k} (hs : s ∈ S) (hij : F.Adj i j)
    (h₁ : coord L (r p) (chordEnd r p last i j) < coord L (r p) centre)
    (h₂ : coord L (r p) centre < coord L (r p) (chordEnd r p last j i))
    (h₃ : coord L (r p) (chordEnd r p last j i) < coord L (r p) (old (r s))) : False := by
  have hij' := slot_lt L r p hr (base_chordEnd r p last i j) (base_chordEnd r p last j i)
    hij.ne (h₁.trans h₂)
  rw [chordEnd_of_right r p last hij'] at h₂ h₃
  have hip : i ≤ p := slot_le L r p hr (base_chordEnd r p last i j) rfl h₁
  have hpj : p ≤ j := slot_le L r p hr rfl rfl h₂
  have hpj' : p < j := lt_of_le_of_ne hpj (by
    rintro rfl
    exact (old_centre L (r p)).not_gt h₂)
  have hjs : j < s := slot_lt L r p hr rfl rfl (by rintro rfl; exact lt_irrefl _ h₃) h₃
  by_cases hi : i = p
  · subst i
    have hj : ¬ j < last := by
      intro hj
      rw [show chordEnd r p last p j = duplicate from ite_eq_left ⟨rfl, hpj', hj⟩] at h₁
      exact (centre_duplicate L (r p)).not_gt h₁
    exact hj (hjs.trans_le (hmax s hs))
  · exact hS hij hp hs (lt_of_le_of_ne hip hi) hpj' (.inr hjs)

private theorem spoke_before_chord (hr : Exposed L r) (hS : StarCompatible F S)
    (hp : p ∈ S) (hlast : last ∈ S) {i j s : Fin k} (hs : s ∈ S) (hij : F.Adj i j)
    (h₁ : coord L (r p) centre < coord L (r p) (chordEnd r p last i j))
    (h₂ : coord L (r p) (chordEnd r p last i j) < coord L (r p) (old (r s)))
    (h₃ : coord L (r p) (old (r s)) < coord L (r p) (chordEnd r p last j i)) : False := by
  have hij' := slot_lt L r p hr (base_chordEnd r p last i j) (base_chordEnd r p last j i)
    hij.ne (h₂.trans h₃)
  rw [chordEnd_of_right r p last hij'] at h₃
  have hpi : p ≤ i := slot_le L r p hr rfl (base_chordEnd r p last i j) h₁
  have his : i < s := slot_lt L r p hr (base_chordEnd r p last i j) rfl (by
    rintro rfl
    exact (old_le_chordEnd L r p last i j).not_gt h₂) h₂
  have hsj : s < j := slot_lt L r p hr rfl rfl (by rintro rfl; exact lt_irrefl _ h₃) h₃
  by_cases hi : p = i
  · subst i
    have hj : j < last := by
      by_contra hj
      rw [show chordEnd r p last p j = old (r p) from ite_eq_right (fun h => hj h.2.2)] at h₁
      exact (old_centre L (r p)).not_gt h₁
    exact hS hij hs hlast his hsj (.inr hj)
  · exact hS hij hs hp his hsj (.inl (lt_of_le_of_ne hpi hi))

private theorem spoke_ordered (hr : Exposed L r) (hmin : ∀ s ∈ S, p ≤ s)
    {a b : SplitPoint D} (h : (spokesGraph r S).Adj a b)
    (hab : coord L (r p) a < coord L (r p) b) :
    (a = old (r p) ∧ b = centre) ∨ ∃ s ∈ S, a = centre ∧ b = old (r s) := by
  rcases h with ⟨s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact .inr ⟨s, hs, rfl, rfl⟩
  · have hsp : s ≤ p := slot_le L r p hr rfl rfl hab
    rw [le_antisymm hsp (hmin s hs)]
    exact .inl ⟨rfl, rfl⟩

theorem addedGraph_uncrossed (hr : Exposed L r) (hF : Chords F) (hS : StarCompatible F S)
    (hp : p ∈ S) (hlast : last ∈ S) (hmin : ∀ s ∈ S, p ≤ s) (hmax : ∀ s ∈ S, s ≤ last)
    {a b c d : SplitPoint D} (hab : (addedGraph r p last F S).Adj a b)
    (hcd : (addedGraph r p last F S).Adj c d)
    (h₁ : coord L (r p) a < coord L (r p) c)
    (h₂ : coord L (r p) c < coord L (r p) b)
    (h₃ : coord L (r p) b < coord L (r p) d) : False := by
  rcases hab with ⟨_, i, j, hij, rfl, rfl⟩ | hab
  · rcases hcd with ⟨_, u, v, huv, rfl, rfl⟩ | hcd
    · exact chord_uncrossed L r p last F hr hF hij huv h₁ h₂ h₃
    · rcases spoke_ordered L r p S hr hmin hcd (h₂.trans h₃) with ⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩
      · exact no_between_old_centre L r p h₂ h₃
      · exact chord_before_spoke L r p last F S hr hS hp hmax hs hij h₁ h₂ h₃
  · rcases spoke_ordered L r p S hr hmin hab (h₁.trans h₂) with ⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩
    · exact no_between_old_centre L r p h₁ h₂
    · rcases hcd with ⟨_, i, j, hij, rfl, rfl⟩ | hcd
      · exact spoke_before_chord L r p last F S hr hS hp hlast hs hij h₁ h₂ h₃
      · rcases spoke_ordered L r p S hr hmin hcd (h₂.trans h₃) with ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
        · exact (old_centre L (r p)).not_gt h₁
        · exact lt_irrefl _ h₁

end Book.SplitPoint
end FiveMinus
