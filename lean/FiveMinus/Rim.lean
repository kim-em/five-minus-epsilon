module

public import FiveMinus.Partitions
public import FiveMinus.Extensions

@[expose] public section

/-! The formal word attached to a filling. The geometric hypothesis says
that disjoint equality components cannot alternate on the boundary.
Terms that would identify adjacent rim vertices disappear. -/
noncomputable section
namespace FiveMinus
open Finset
open scoped Classical
variable {k l : ℕ} {V Q : Type*} {H : SimpleGraph (Fin k)}

def Respects (H : SimpleGraph (Fin k)) (p : Setoid (Fin k)) :=
  ∀ i j, H.Adj i j → ¬ p.r i j

abbrev RimIndex (H : SimpleGraph (Fin k)) :=
  {p : NoncrossingPartition k // Respects H p.val}

def RimIndex.agrees (i : RimIndex H) (c : Fin k → Q) :=
  ∀ a b, i.val.val.r a b → c a = c b

def readRim (H : SimpleGraph (Fin k)) (c : Fin k → Q) :
    (RimIndex H → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : RimIndex H, if i.agrees c then LinearMap.proj i else 0

theorem readRim_single (i : RimIndex H) (c : Fin k → Q) :
    readRim H c (Pi.single i 1) = if i.agrees c then 1 else 0 := by
  rw [readRim, LinearMap.sum_apply, sum_eq_single i]
  · split <;> simp
  · intro j _ h
    split <;> simp [Pi.single_eq_of_ne h]
  · simp

namespace Filling
variable (p : Filling (Fin k) V)

def part (s : Finset (Sym2 V)) : Setoid (Fin k) := Setoid.ker (p.links s)

def NoCrossing : Prop :=
  ∀ s ∈ p.neqs.powerset, ∀ ⦃a b c d : Fin k⦄,
    a < b → b < c → c < d → p.links s a = p.links s c →
      p.links s b = p.links s d → p.links s a = p.links s b

def active (H : SimpleGraph (Fin k)) :=
  p.neqs.powerset.filter fun s => Respects H (p.part s)

def label (h : p.NoCrossing) (s : ↥(p.active H)) : RimIndex H :=
  ⟨⟨p.part s, h _ (mem_filter.mp s.property).1⟩, (mem_filter.mp s.property).2⟩

def number (H : SimpleGraph (Fin k)) :=
  (Fintype.equivFin ↥(p.active H)).symm

variable [Finite V]

structure Fits (l : ℕ) : Prop where
  vertices : Nat.card V ≤ l
  edges : p.neqs.card ≤ 3 * l

def word (H : SimpleGraph (Fin k)) (h : p.NoCrossing) (sz : p.Fits l) :
    Word (RimIndex H) l where
  count := Fintype.card ↥(p.active H)
  size := by
    rw [Fintype.card_coe]
    exact (card_filter_le _ _).trans ((card_powerset _).le.trans
      (Nat.pow_le_pow_right (by decide) sz.edges))
  index i := p.label h (p.number H i)
  negative i := decide (Odd (p.number H i).val.card)
  degree i := p.power (p.number H i)
  bound i := (free_le _ _).trans sz.vertices

theorem sign_eq (H : SimpleGraph (Fin k)) (h : p.NoCrossing) (sz : p.Fits l)
    (i : Fin (p.word H h sz).count) :
    ((p.word H h sz).sign i : ℝ) = (-1 : ℝ) ^ (p.number H i).val.card := by
  rcases Nat.even_or_odd (p.number H i).val.card with he | ho
  · simp [Word.sign, word, ← Nat.not_even_iff_odd, he, he.neg_one_pow]
  · simp [Word.sign, word, ho, ho.neg_one_pow]

theorem count_active [Finite Q] {c : Fin k → Q} (hc : Respects H (Setoid.ker c)) :
    (p.count c : ℝ) =
    ∑ s ∈ p.active H, (-1 : ℝ) ^ s.card *
      (if Compatible (p.links s) c then (Nat.card Q : ℝ) ^ p.power s else 0) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (p.inclusion c)
  push_cast at h
  rw [h, active, sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases hs : Compatible (p.links s) c
  · have ok : Respects H (p.part s) :=
      fun i j hij he => hc i j hij (hs i j he)
    simp [ok, hs]
  · simp [hs]


end Filling

def Word.atRim (w : Word (RimIndex H) l) (c : Fin k → Q) (x : ℝ) :=
  ∑ i, (w.sign i : ℝ) * (if (w.index i).agrees c then x ^ w.degree i else 0)

theorem Word.read_five (w : Word (RimIndex H) l) (c : Fin k → Q) :
    readRim H c w.vector = w.atRim c 5 := by
  rw [Word.vector_eq, map_sum]
  unfold atRim
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  have ht := readRim_single (w.index i) c
  convert congrArg (fun z => (w.sign i : ℝ) * 5 ^ w.degree i * z) ht using 1
  · congr 3; exact Subsingleton.elim _ _
  split <;> simp

namespace Filling
variable [Finite V] (p : Filling (Fin k) V) (h : p.NoCrossing) (sz : p.Fits l)
include h sz

theorem word_count [Finite Q] {c : Fin k → Q} (hc : Respects H (Setoid.ker c)) :
    (p.word H h sz).atRim c (Nat.card Q) = p.count c := by
  rw [count_active p hc, sum_subtype (p.active H) (p := fun s => s ∈ p.active H) (fun _ => Iff.rfl),
    ← Equiv.sum_comp (p.number H)]
  unfold Word.atRim
  apply sum_congr rfl
  intro i _
  rw [sign_eq]
  rfl

theorem vector_count {c : Fin k → Fin 5} (hc : Respects H (Setoid.ker c)) :
    readRim H c (p.word H h sz).vector = p.count c := by
  rw [Word.read_five]
  simpa using p.word_count h sz hc

theorem vector_nonneg {c : Fin k → Fin 5} (hc : Respects H (Setoid.ker c)) :
    0 ≤ readRim H c (p.word H h sz).vector := by
  rw [p.vector_count h sz hc]
  positivity

theorem vector_positive {c : Fin k → Fin 5} (hc : Respects H (Setoid.ker c))
    (f : V → Fin 5) (hf : p.Allows c f) :
    0 < readRim H c (p.word H h sz).vector := by
  rw [p.vector_count h sz hc, Nat.cast_pos, count, Nat.card_pos_iff]
  exact ⟨⟨⟨f,hf⟩⟩, inferInstance⟩

end Filling
end FiveMinus
