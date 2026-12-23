module

public import FiveMinus.Cone

@[expose] public section

/-! Extract a critical filling from a family of targets and restrict its witness along an
exterior gluing map. -/

namespace FiveMinus

/-- Test cones for fillings on one rim, ordered by a rank that decreases on proper subgraphs. -/
structure TestFamily (D : Type) [Fintype D] (unit : D → ℝ) where
  I : Type
  rank : I → ℕ
  proper : I → I → Prop
  decrease : ∀ {i j}, proper i j → rank i < rank j
  target : I → D → ℝ
  cone : I → PointedCone ℝ (D → ℝ)
  mono : ∀ {i j}, proper i j → cone i ≤ cone j
  unitInterior : ∀ i, unit ∈ interior (cone i : Set (D → ℝ))
  eval : StrongDual ℝ (D → ℝ)
  evalUnit : eval unit = 1
  evalNonneg : ∀ i x, x ∈ cone i → 0 ≤ eval x
  evalPositive : ∀ i, 0 < eval (target i)

namespace TestFamily

variable {D : Type} [Fintype D] {unit : D → ℝ}

/-- A critical target has a normalized witness which vanishes on it and is positive on each
proper subgraph. -/
def Critical (p : TestFamily D unit) (j : p.I) : Prop :=
  ∃ f : StrongDual ℝ (D → ℝ),
    f unit = 1 ∧ (∀ x ∈ p.cone j, 0 ≤ f x) ∧ f (p.target j) = 0 ∧
      (∀ i, p.proper i j → 0 < f (p.target i))

/-- A target without a reserve has a critical target among itself and its descendants under
proper subgraph inclusion. -/
theorem extract_below (p : TestFamily D unit) (j : p.I)
    (h : ¬ HasReserve (p.cone j) unit (p.target j)) :
    ∃ i, Relation.ReflTransGen p.proper i j ∧ p.Critical i := by
  let failures : Set p.I :=
    {i | Relation.ReflTransGen p.proper i j ∧ ¬ HasReserve (p.cone i) unit (p.target i)}
  have hfailures : failures.Nonempty := ⟨j, Relation.ReflTransGen.refl, h⟩
  obtain ⟨i, hi, hmin⟩ := (measure p.rank).wf.has_min failures hfailures
  have hpath : Relation.ReflTransGen p.proper i j := hi.1
  obtain ⟨f, hunit, hnonneg, hzero⟩ := exists_normalized_zero_witness (p.unitInterior i) hi.2
    p.eval p.evalUnit (p.evalNonneg i) (p.evalPositive i)
  refine ⟨i, hpath, f, hunit, hnonneg, hzero, ?_⟩
  intro l hl
  have hreserve : HasReserve (p.cone l) unit (p.target l) := by
    by_contra hfail
    have hlmem : l ∈ failures := ⟨hpath.head hl, hfail⟩
    exact hmin l hlmem (p.decrease hl)
  exact hreserve.eval_pos f hunit (fun x hx => hnonneg x (p.mono hl hx))

/-- A family containing a target without a reserve contains a critical target. -/
theorem extract (p : TestFamily D unit) (j : p.I)
    (h : ¬ HasReserve (p.cone j) unit (p.target j)) : ∃ i, p.Critical i := by
  obtain ⟨i, _, hi⟩ := p.extract_below j h
  exact ⟨i, hi⟩

/-- A gluing map restricts a critical witness when it preserves the target, sends smaller tests
into the original cone, and sends the empty filling and all proper subgraphs to proper subgraphs
of the original target. -/
theorem Critical.restrict {E : Type} [Fintype E] {innerUnit : E → ℝ}
    {p : TestFamily D unit} {q : TestFamily E innerUnit} {j : p.I} {k : q.I}
    (h : p.Critical j) (glue : (E → ℝ) →L[ℝ] (D → ℝ))
    (hcone : ∀ x ∈ q.cone k, glue x ∈ p.cone j)
    (htarget : glue (q.target k) = p.target j)
    (hempty : ∃ i, p.proper i j ∧ glue innerUnit = p.target i)
    (hproper : ∀ i, q.proper i k → ∃ l, p.proper l j ∧ glue (q.target i) = p.target l) :
    q.Critical k := by
  obtain ⟨f, _, hnonneg, hzero, hpos⟩ := h
  obtain ⟨i, hi, hinner⟩ := hempty
  have hscale : 0 < f (glue innerUnit) := hinner ▸ hpos i hi
  refine ⟨(f (glue innerUnit))⁻¹ • f.comp glue, ?_, ?_, ?_, ?_⟩
  · change (f (glue innerUnit))⁻¹ * f (glue innerUnit) = 1
    exact inv_mul_cancel₀ hscale.ne'
  · intro x hx
    change 0 ≤ (f (glue innerUnit))⁻¹ * f (glue x)
    exact mul_nonneg (inv_nonneg.mpr hscale.le) (hnonneg _ (hcone x hx))
  · change (f (glue innerUnit))⁻¹ * f (glue (q.target k)) = 0
    rw [htarget, hzero, mul_zero]
  · intro l hl
    obtain ⟨l', hl', hglue⟩ := hproper l hl
    change 0 < (f (glue innerUnit))⁻¹ * f (glue (q.target l))
    rw [hglue]
    exact mul_pos (inv_pos.mpr hscale) (hpos l' hl')

end TestFamily
end FiveMinus
