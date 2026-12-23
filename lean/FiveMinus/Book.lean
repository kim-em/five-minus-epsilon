module

public import FiveMinus.Drawing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! A two-page book drawing by parabolic arcs, with vertices on the real axis. -/
noncomputable section
namespace FiveMinus.Book
open SimpleGraph
open scoped unitInterval Classical
variable {V : Type*}

def along (a b : ℝ) (t : I) := (1 - (t : ℝ)) * a + t * b

def height (a b x : ℝ) := (x - a) * (b - x)

def sign (p : Bool) : ℝ := if p then 1 else -1

def arc (a b : ℝ) (p : Bool) : Path (a, (0 : ℝ)) (b, 0) where
  toFun t := (along a b t, sign p * height a b (along a b t))
  continuous_toFun := by unfold height along; fun_prop
  source' := by simp [along, height]
  target' := by simp [along, height]

theorem arc_reverse (a b : ℝ) (p : Bool) : arc b a p = (arc a b p).symm := by
  apply Path.ext
  funext t
  apply Prod.ext <;> simp [along, height, arc] <;> ring_nf; simp

theorem simple {a b : ℝ} (h : a ≠ b) (p : Bool) : Function.Injective (arc a b p) := by
  intro s t eq
  have e : along a b s = along a b t := congrArg Prod.fst eq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((s : ℝ) - t) * (a - b) = 0 from by
    unfold along at e; linarith)).resolve_right (sub_ne_zero.mpr h)

theorem between {a b : ℝ} (h : a ≠ b) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    min a b < along a b t ∧ along a b t < max a b := by
  have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun e => h0 (Subtype.ext e.symm))
  have hu : 0 < 1 - (t : ℝ) := sub_pos.mpr
    (lt_of_le_of_ne t.property.2 (fun e => h1 (Subtype.ext e)))
  unfold along
  rcases lt_or_gt_of_ne h with ab | ba
  · rw [min_eq_left ab.le, max_eq_right ab.le]
    constructor <;> nlinarith [mul_pos ht (sub_pos.mpr ab), mul_pos hu (sub_pos.mpr ab)]
  · rw [min_eq_right ba.le, max_eq_left ba.le]
    constructor <;> nlinarith [mul_pos ht (sub_pos.mpr ba), mul_pos hu (sub_pos.mpr ba)]

theorem ordered (a b x : ℝ) : height a b x = height (min a b) (max a b) x := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; unfold height; ring

theorem height_pos {a b x : ℝ} (h : min a b < x ∧ x < max a b) : 0 < height a b x := by
  rw [ordered]
  exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)

theorem nested {a b c d x : ℝ} (h1 : a ≤ c) (h2 : d ≤ b) (h : c < x ∧ x < d)
    (eq : height a b x = height c d x) : a = c ∧ b = d := by
  have h3 : 0 < x - c := sub_pos.mpr h.1
  have h4 : 0 < d - x := sub_pos.mpr h.2
  unfold height at eq
  have hz := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  constructor
  · by_contra ne
    nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne h1 ne)) h4,
      mul_nonneg h3.le (sub_nonneg.mpr h2)]
  · by_contra ne
    nlinarith [mul_pos h3 (sub_pos.mpr (lt_of_le_of_ne h2 (Ne.symm ne))),
      mul_nonneg (sub_nonneg.mpr h1) h4.le]

theorem collision {a b c d x : ℝ}
    (h : a < x ∧ x < b) (k : c < x ∧ x < d)
    (eq : height a b x = height c d x)
    (ac : ¬(a < c ∧ c < b ∧ b < d)) (ca : ¬(c < a ∧ a < d ∧ d < b)) :
    a = c ∧ b = d := by
  by_cases le : a ≤ c ∧ d ≤ b
  · exact nested le.1 le.2 k eq
  have h' : c ≤ a ∧ b ≤ d := by grind
  obtain ⟨e,f⟩ := nested h'.1 h'.2 h eq.symm
  exact ⟨e.symm,f.symm⟩

structure Layout (G : SimpleGraph V) where
  coord : V ↪ ℝ
  page : V → V → Bool
  symm : ∀ a b, page a b = page b a
  uncrossed : ∀ {a b c d}, G.Adj a b → G.Adj c d → page a b = page c d →
    coord a < coord c → coord c < coord b → coord b < coord d → False

namespace Layout
variable {G : SimpleGraph V} (L : Layout G)

theorem no_cross {a b c d : V} (h : G.Adj a b) (k : G.Adj c d)
    (eq : L.page a b = L.page c d) :
    ¬ (min (L.coord a) (L.coord b) < min (L.coord c) (L.coord d) ∧
      min (L.coord c) (L.coord d) < max (L.coord a) (L.coord b) ∧
      max (L.coord a) (L.coord b) < max (L.coord c) (L.coord d)) := by
  rcases le_total (L.coord a) (L.coord b) with ab | ab <;>
    rcases le_total (L.coord c) (L.coord d) with cd | cd <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, ab, cd]
  · exact fun ⟨x,y,z⟩ => L.uncrossed h k eq x y z
  · exact fun ⟨x,y,z⟩ => L.uncrossed h k.symm (eq.trans (L.symm c d)) x y z
  · exact fun ⟨x,y,z⟩ => L.uncrossed h.symm k ((L.symm b a).trans eq) x y z
  · exact fun ⟨x,y,z⟩ => L.uncrossed h.symm k.symm
      ((L.symm b a).trans (eq.trans (L.symm c d))) x y z

def path {a b : V} (_ : G.Adj a b) := arc (L.coord a) (L.coord b) (L.page a b)

theorem clear {a b : V} (h : G.Adj a b) (t : I) (ht : t ≠ 0) (hu : t ≠ 1) (w : V) :
    L.path h t ≠ (L.coord w, 0) := by
  intro eq
  have e : sign (L.page a b) * height (L.coord a) (L.coord b) (along (L.coord a) (L.coord b) t) = 0 :=
    congrArg Prod.snd eq
  exact (mul_ne_zero (by cases L.page a b <;> simp [sign])
    (height_pos (between (L.coord.injective.ne h.ne) t ht hu)).ne') e

def drawing : G.PlaneDrawing where
  pos := ⟨fun a => (L.coord a, 0), fun _ _ h => L.coord.injective (congrArg Prod.fst h)⟩
  arc := fun h => L.path h
  simple h := simple (L.coord.injective.ne h.ne) _
  reverse := by
    intro a b h
    unfold path
    rw [L.symm b a, arc_reverse]
  clear := fun h => L.clear h
  disjoint := by
    intro a b c d h k s t hs hu e
    have ht : t ≠ 0 := by
      intro eq; subst t; exact L.clear h s hs hu c (e.trans (L.path k).source)
    have hv : t ≠ 1 := by
      intro eq; subst t; exact L.clear h s hs hu d (e.trans (L.path k).target)
    let x := along (L.coord a) (L.coord b) s
    have ex : x = along (L.coord c) (L.coord d) t := congrArg Prod.fst e
    have hy : sign (L.page a b) * height (L.coord a) (L.coord b) x =
        sign (L.page c d) * height (L.coord c) (L.coord d) x := by
      conv_rhs => rw [ex]
      exact congrArg Prod.snd e
    have hx := between (L.coord.injective.ne h.ne) s hs hu
    have hk := between (L.coord.injective.ne k.ne) t ht hv
    rw [← ex] at hk
    have hpage : L.page a b = L.page c d := by
      have aux {p q : Bool} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
          (he : sign p * r = sign q * s) : p = q := by
        cases p <;> cases q <;> simp [sign] at * <;> linarith
      exact aux (height_pos hx) (height_pos hk) hy
    rw [hpage] at hy
    have hh := mul_left_cancel₀ (show sign (L.page c d) ≠ 0 by cases L.page c d <;> simp [sign]) hy
    rw [ordered (L.coord a), ordered (L.coord c)] at hh
    obtain ⟨u,v⟩ := collision hx hk hh (L.no_cross h k hpage) (L.no_cross k h hpage.symm)
    rcases le_total (L.coord a) (L.coord b) with ab | ab <;>
      rcases le_total (L.coord c) (L.coord d) with cd | cd <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, ab, cd,
          L.coord.injective.eq_iff] at u v <;> tauto
end Layout
end FiveMinus.Book
