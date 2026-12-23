module

public import FiveMinus.Constraints
public import FiveMinus.Gluing

@[expose] public section

/-! Forest functionals and their complements from planar augmentations of an exterior. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {n k : ℕ}

theorem subtype_indicator (P : V → Prop) [DecidablePred P] :
    (Nat.card {x // P x} : ℝ) = ∑ x : V, if P x then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem solutions_step (s t : Finset (Sym2 V)) (e : Sym2 V) (q : ℕ) :
    (Nat.card (Solutions s t (Fin q)) : ℝ) =
      Nat.card (Solutions (insert e s) t (Fin q)) +
      (Nat.card (Solutions s (insert e t) (Fin q)) : ℝ) := by
  unfold Solutions
  rw [subtype_indicator, subtype_indicator, subtype_indicator, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases he : (e.map f).IsDiag <;> simp [Matches, Avoids, he] <;> grind

omit [Fintype V] in
theorem components_mono {s t : Finset (Sym2 V)} (h : s ⊆ t) : components s ≤ components t :=
  fun _ _ adj => ⟨h adj.1, adj.ne⟩

theorem constraint_difference (closed : ContractionClosed.{u}) (size : Fintype.card V < n)
    (s t : Finset (Sym2 V)) (hp : (components (s ∪ t)).IsPlanar)
    {a b : ℝ → ℝ} (pa : PolynomialFn a) (pb : PolynomialFn b)
    (ha : ∀ q : ℕ, a q = Nat.card (Solutions ∅ t (Fin q)))
    (hb : ∀ q : ℕ, b q = Nat.card (Solutions s t (Fin q))) :
    SumBelow.{u} n (fun x => a x - b x) := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    have : a = b := pa.ext pb fun q => (ha q).trans (hb q).symm
    simpa [this] using (SumBelow.zero (n := n) : SumBelow.{u} n _)
  | @insert e s _ ih =>
    have hs := hp.mono (components_mono (show s ∪ t ⊆ insert e s ∪ t by grind))
    obtain ⟨f, hf, ef⟩ := represented_constraints closed s t size hs
    have ht := hp.mono (components_mono (show s ∪ insert e t ⊆ insert e s ∪ t by grind))
    obtain ⟨g, hg, eg⟩ := represented_constraints closed s (insert e t) size ht
    have eq : f = fun x => b x + g x := hf.poly.ext (pb.add hg.poly) fun q => by
      exact (ef q).trans ((solutions_step s t e q).trans (congrArg₂ (· + ·) (hb q).symm (eg q).symm))
    have h := (ih hs hf.poly ef).add hg
    rw [eq] at h
    simpa only [← sub_sub, sub_add_cancel] using h

def solutionColoring (G : SimpleGraph V) (s : Finset (Sym2 V)) (q : ℕ) :
    Solutions s G.edgeFinset (Fin q) ≃ {f : G.Coloring (Fin q) // Matches s f} where
  toFun f := ⟨Coloring.mk f.val fun {v w} h => by
    simpa using f.property.2 s(v,w) (by simpa), f.property.1⟩
  invFun f := ⟨f.val, f.property, by
    intro e he
    induction e using Sym2.ind with
    | mk i j => simpa using f.val.valid (show G.Adj i j by simpa using he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem chrom_solutions (G : SimpleGraph V) (q : ℕ) :
    chrom G q = Nat.card (Solutions ∅ G.edgeFinset (Fin q)) := by
  rw [chrom_nat, Nat.card_congr (solutionColoring G ∅ q)]
  simp [Matches]

namespace Outside
variable {H : SimpleGraph (Fin k)} (o : Outside H V)

structure Augmentation (i : RimIndex H) where
  edges : Finset (Sym2 V)
  planar : (components (edges ∪ o.G.edgeFinset)).IsPlanar
  agrees : ∀ (q : ℕ) (f : o.G.Coloring (Fin q)), Matches edges f ↔ i.agrees (o.boundary f)

def forestsOf (closed : ContractionClosed.{u}) (size : Fintype.card V < n)
    (aug : ∀ i, o.Augmentation i) : o.Forests n := by
  choose f hf eq using fun i =>
    represented_constraints closed (aug i).edges o.G.edgeFinset size (aug i).planar
  refine ⟨f, hf, fun i => constraint_difference closed size _ _ (aug i).planar
    (polynomial_chrom _) (hf i).poly (chrom_solutions _) (eq i), ?_⟩
  intro i q
  have h : f i q = Nat.card (Solutions (aug i).edges o.G.edgeFinset (Fin q)) := eq i q
  rw [h, Nat.card_congr (solutionColoring _ _ _), subtype_indicator]
  exact sum_congr rfl fun g _ => if_congr ((aug i).agrees q g) rfl rfl
end Outside
end FiveMinus
