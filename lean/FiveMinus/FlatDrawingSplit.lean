module

public import FiveMinus.FlatDrawingOrder

@[expose] public section

/-! Splitting an exposed book vertex keeps the three new positions available on its upper page. -/

noncomputable section
namespace FiveMinus.Book.SplitPoint
open SimpleGraph Function
open scoped Classical

variable {D : Type*} {G : SimpleGraph D} (L : Layout G) (pivot : D)

/-- Upper edges directed to the right at the pivot use its duplicate. -/
def endpoint (a b : D) : SplitPoint D :=
  if a = pivot ∧ L.coord a < L.coord b ∧ L.page a b = true then duplicate else old a

@[simp] theorem base_endpoint (a b : D) : base pivot (endpoint L pivot a b) = a := by
  unfold endpoint
  split_ifs with h
  · exact h.1.symm
  · rfl

theorem endpoint_ne_centre (a b : D) : endpoint L pivot a b ≠ centre := by
  unfold endpoint
  split_ifs <;> simp [duplicate, centre, old]

theorem endpoint_of_right (a b : D) (h : L.coord b < L.coord a) :
    endpoint L pivot a b = old a := by
  simp [endpoint, h.not_gt]

theorem endpoint_of_left (a b : D) (h : L.coord a < L.coord b) :
    endpoint L pivot a b = if a = pivot ∧ L.page a b = true then duplicate else old a := by
  simp [endpoint, h]

theorem old_le_endpoint [Fintype D] (a b : D) :
    coord L pivot (old a) ≤ coord L pivot (endpoint L pivot a b) := by
  unfold endpoint
  split_ifs with h
  · rw [h.1]
    exact ((old_centre L pivot).trans (centre_duplicate L pivot)).le
  · exact le_rfl

theorem endpoint_max_of_upper [Fintype D] {a b : D} (hab : L.coord a < L.coord b)
    (hp : L.page a b = true) {z : SplitPoint D} (hz : base pivot z = a) :
    coord L pivot z ≤ coord L pivot (endpoint L pivot a b) := by
  by_cases ha : a = pivot
  · have hend : endpoint L pivot a b = duplicate := ite_eq_left ⟨ha, hab, hp⟩
    rw [hend]
    apply le_of_not_gt
    intro h
    rcases (coord_lt_iff L pivot).mp h with hlt | ⟨_, hl⟩
    · simp only [base_duplicate, hz, ha, lt_self_iff_false] at hlt
    · exact (layer_le_two z).not_gt hl
  · have hend : endpoint L pivot a b = old a := by simp [endpoint, ha]
    rw [hend]
    cases z with
    | inl z =>
      change z = a at hz
      subst z
      exact le_rfl
    | inr z => exact (ha hz.symm).elim

theorem old_min [Fintype D] {a : D} {z : SplitPoint D} (hz : base pivot z = a) :
    coord L pivot (old a) ≤ coord L pivot z := by
  apply le_of_not_gt
  intro h
  rcases (coord_lt_iff L pivot).mp h with hlt | ⟨_, hl⟩
  · simp only [base_old, hz, lt_self_iff_false] at hlt
  · exact (Nat.not_lt_zero _) hl

/-- Every original edge has one edge between its prescribed copies. -/
def oldGraph : SimpleGraph (SplitPoint D) where
  Adj x y := ∃ a b, G.Adj a b ∧ x = endpoint L pivot a b ∧ y = endpoint L pivot b a
  symm := by
    constructor
    rintro x y ⟨a, b, hab, rfl, rfl⟩
    exact ⟨b, a, hab.symm, rfl, rfl⟩
  loopless := by
    constructor
    rintro x ⟨a, b, hab, hx, hy⟩
    exact hab.ne (by simpa only [base_endpoint] using congrArg (base pivot) (hx.symm.trans hy))

def splitGraph : SimpleGraph (SplitPoint D) :=
  oldGraph L pivot ⊔ edge (old pivot) duplicate

theorem splitGraph_old_adj {a b : D} (h : G.Adj a b) :
    (splitGraph L pivot).Adj (endpoint L pivot a b) (endpoint L pivot b a) :=
  .inl ⟨a, b, h, rfl, rfl⟩

theorem splitGraph_pivot_adj : (splitGraph L pivot).Adj (old pivot) duplicate := by
  apply Or.inr
  exact (edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, by simp [old, duplicate]⟩

private def splitPage (a b : SplitPoint D) : Bool :=
  if base pivot a = base pivot b then false else L.page (base pivot a) (base pivot b)

private theorem splitPage_old {a b : D} (h : G.Adj a b) :
    splitPage L pivot (endpoint L pivot a b) (endpoint L pivot b a) = L.page a b := by
  simp [splitPage, h.ne]

private theorem connector_ordered [Fintype D] {a b : SplitPoint D}
    (h : (edge (old pivot) duplicate).Adj a b) (hab : coord L pivot a < coord L pivot b) :
    a = old pivot ∧ b = duplicate := by
  rcases ((edge_adj _ _ _ _).mp h).1 with h | ⟨rfl, rfl⟩
  · exact h
  · exact (((old_centre L pivot).trans (centre_duplicate L pivot)).not_gt hab).elim

private theorem splitOld_uncrossed [Fintype D] {a b c d : D} (ab : G.Adj a b) (cd : G.Adj c d)
    (hp : L.page a b = L.page c d)
    (h₁ : coord L pivot (endpoint L pivot a b) < coord L pivot (endpoint L pivot c d))
    (h₂ : coord L pivot (endpoint L pivot c d) < coord L pivot (endpoint L pivot b a))
    (h₃ : coord L pivot (endpoint L pivot b a) < coord L pivot (endpoint L pivot d c)) : False := by
  have hab := base_lt_of_ne L pivot (h₁.trans h₂) (by simpa only [base_endpoint] using ab.ne)
  have hcd := base_lt_of_ne L pivot (h₂.trans h₃) (by simpa only [base_endpoint] using cd.ne)
  simp only [base_endpoint] at hab hcd
  have hac : a ≠ c := by
    rintro rfl
    rw [endpoint_of_left L pivot a b hab, endpoint_of_left L pivot a d hcd, hp] at h₁
    exact (lt_irrefl _ h₁)
  have hcb : c ≠ b := by
    rintro rfl
    rw [endpoint_of_right L pivot c a hab] at h₂
    exact (old_le_endpoint L pivot c d).not_gt h₂
  have hbd : b ≠ d := by
    rintro rfl
    rw [endpoint_of_right L pivot b a hab, endpoint_of_right L pivot b c hcd] at h₃
    exact (lt_irrefl _ h₃)
  exact L.uncrossed ab cd hp
    (by simpa only [base_endpoint] using
      (base_lt_of_ne L pivot h₁ (by simpa only [base_endpoint] using hac)))
    (by simpa only [base_endpoint] using
      (base_lt_of_ne L pivot h₂ (by simpa only [base_endpoint] using hcb)))
    (by simpa only [base_endpoint] using
      (base_lt_of_ne L pivot h₃ (by simpa only [base_endpoint] using hbd)))

@[no_expose] def splitLayout [Fintype D] : Layout (splitGraph L pivot) where
  coord := coord L pivot
  page := splitPage L pivot
  symm a b := by simp [splitPage, eq_comm, L.symm]
  uncrossed := by
    intro a b c d hab hcd hp h₁ h₂ h₃
    rcases hab with ⟨x, y, hxy, rfl, rfl⟩ | hab
    · rcases hcd with ⟨z, w, hzw, rfl, rfl⟩ | hcd
      · simp only [splitPage_old L pivot hxy, splitPage_old L pivot hzw] at hp
        exact splitOld_uncrossed L pivot hxy hzw hp h₁ h₂ h₃
      · obtain ⟨rfl, rfl⟩ := connector_ordered L pivot hcd (h₂.trans h₃)
        exact endpoint_ne_centre L pivot y x (centre_only_between L pivot h₂ h₃)
    · obtain ⟨rfl, rfl⟩ := connector_ordered L pivot hab (h₁.trans h₂)
      rcases hcd with ⟨z, w, hzw, rfl, rfl⟩ | hcd
      · exact endpoint_ne_centre L pivot z w (centre_only_between L pivot h₁ h₂)
      · obtain ⟨rfl, rfl⟩ := connector_ordered L pivot hcd (h₂.trans h₃)
        exact lt_irrefl _ h₁

@[simp] theorem splitLayout_coord [Fintype D] : (splitLayout L pivot).coord = coord L pivot := (rfl)

/-- Copies of any exposed slot are still upper-page exposed after splitting the pivot. -/
theorem splitLayout_exposed [Fintype D] {k : ℕ} {r : Fin k → D} (hr : Exposed L r)
    {a b z : SplitPoint D} (he : (splitGraph L pivot).Adj a b)
    (hp : (splitLayout L pivot).page a b = true) {i : Fin k} (hz : base pivot z = r i)
    (h₁ : coord L pivot a < coord L pivot z) (h₂ : coord L pivot z < coord L pivot b) : False := by
  rcases he with ⟨x, y, hxy, rfl, rfl⟩ | he
  · have hpage : L.page x y = true := (splitPage_old L pivot hxy).symm.trans hp
    have hlt := base_lt_of_ne L pivot (h₁.trans h₂) (by simpa only [base_endpoint] using hxy.ne)
    simp only [base_endpoint] at hlt
    have hzx : base pivot z ≠ x := fun eq => (endpoint_max_of_upper L pivot hlt hpage eq).not_gt h₁
    have hzy : base pivot z ≠ y := fun eq => by
      rw [endpoint_of_right L pivot y x hlt] at h₂
      exact (old_min L pivot eq).not_gt h₂
    exact hr.clear hxy hpage i
      (by simpa only [base_endpoint, hz] using
        (base_lt_of_ne L pivot h₁ (by simpa only [base_endpoint] using hzx.symm)))
      (by simpa only [base_endpoint, hz] using
        (base_lt_of_ne L pivot h₂ (by simpa only [base_endpoint] using hzy)))
  · obtain ⟨rfl, rfl⟩ := connector_ordered L pivot he (h₁.trans h₂)
    change splitPage L pivot (old pivot) duplicate = true at hp
    simp [splitPage] at hp

end FiveMinus.Book.SplitPoint
