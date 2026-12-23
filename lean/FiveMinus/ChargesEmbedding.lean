module

public import FiveMinus.ChargesLocal

@[expose] public section

/-! Relating the rule at deep fives to cyclic rotations and to the face
corner incidences of the embedded interior graph. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Finset
open scoped BigOperators Classical

variable {V O F : Type*} [Fintype V]
variable {C : DiscCounts V O F}

namespace SectorIncidence

/-- A change of starting position is a relabelling of the five sectors.
Gap addresses themselves are independent of this relabelling. -/
def reindex (S : SectorIncidence C) (rotation : V → Equiv.Perm (Fin 5)) : SectorIncidence C where
  sector v i := S.sector v (rotation v i)
  boundary := S.boundary
  outerVertex := fun v i o h => S.outerVertex v (rotation v i) o h
  boundedVertex := fun v i f j h => S.boundedVertex v (rotation v i) f j h
  uniqueGap := by
    intro w w' i i' hw hw' hgap h
    obtain ⟨e, hi⟩ := S.uniqueGap w w' (rotation w i) (rotation w' i') hw hw' hgap h
    subst w'
    exact ⟨rfl, (rotation w).injective hi⟩
  adjacentCorners := S.adjacentCorners
  simpleFour := S.simpleFour

theorem reindex_gap_count (S : SectorIncidence C) (rotation : V → Equiv.Perm (Fin 5)) (v : V) :
    ((S.reindex rotation).gapPositions v).card = (S.gapPositions v).card := by
  apply Finset.card_equiv (rotation v)
  intro i
  change i ∈ (S.reindex rotation).gapPositions v ↔ rotation v i ∈ S.gapPositions v
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩

/-- Start immediately before the unique gap, when it exists. -/
def gapStart (S : SectorIncidence C) (v : V) : Fin 5 :=
  if h : (S.gapPositions v).card = 1 then
    Classical.choose (Finset.card_eq_one.mp h)
  else 0

def shift (S : SectorIncidence C) (v : V) : Equiv.Perm (Fin 5) :=
  Equiv.addRight (S.gapStart v)

theorem shift_add (S : SectorIncidence C) (v : V) (i j : Fin 5) :
    S.shift v (i + j) = S.shift v i + j := by
  show i + j + S.gapStart v = i + S.gapStart v + j
  ac_rfl

theorem shifted_single_gap (S : SectorIncidence C) (w : V)
    (h : ((S.reindex S.shift).gapPositions w).card = 1) :
    (S.reindex S.shift).sector w 0 ≠ .triangle := by
  rw [S.reindex_gap_count] at h
  have hs := Classical.choose_spec (Finset.card_eq_one.mp h)
  have hm : Classical.choose (Finset.card_eq_one.mp h) ∈ S.gapPositions w := by
    exact (congrArg (fun t : Finset (Fin 5) =>
      Classical.choose (Finset.card_eq_one.mp h) ∈ t) hs).mpr (Finset.mem_singleton_self _)
  have ht := (Finset.mem_filter.mp hm).2
  simpa [reindex, shift, gapStart, h] using ht

end SectorIncidence

/-- A cyclic rotation of the interior neighbours. Removing rim neighbours
leaves the cyclic order on the remaining neighbours. -/
structure InteriorRotation (C : DiscCounts V O F) where
  next : ∀ v, Equiv.Perm (InteriorNeighbor C v)
  number : ∀ v, Fin (C.neighbors v).card ≃ InteriorNeighbor C v
  next_number : ∀ v i, next v (number v i) = number v (advance i)

omit [Fintype V] in
theorem InteriorRotation.no_two_cycle_at_seven (rot : InteriorRotation C) (G : InteriorGraph C)
    (v : V) (hseven : C.degree v = 7) (hcontact : C.contact v = 0) (x : InteriorNeighbor C v) :
    rot.next v (rot.next v x) ≠ x := by
  have hn : (C.neighbors v).card = 7 := by
    have := G.degreeEq v
    omega
  obtain ⟨i, rfl⟩ := (rot.number v).surjective x
  rw [rot.next_number, rot.next_number]
  intro h
  have he := (rot.number v).injective h
  have hi := i.isLt
  have hv := congrArg Fin.val he
  simp only [advance, hn] at hi hv
  omega

/-- The two relations at a triangular sector follow its boundary across
the opposite side of the central spokes. They refer to the actual rotation
at the other two vertices. -/
structure LinkEmbedding (C : DiscCounts V O F) (S : SectorIncidence C) (G : InteriorGraph C) where
  rotation : InteriorRotation C
  link : V → Fin 5 → V
  injective : ∀ w ∈ C.deepFives, Function.Injective (link w)
  adjacent : ∀ w ∈ C.deepFives, ∀ i, link w i ∈ C.neighbors w
  triangular : ∀ w (hw : w ∈ C.deepFives) i, S.sector w i = .triangle →
    ((rotation.next (link w i)).symm ⟨w, G.symmetric _ _ (adjacent w hw i)⟩).val =
      link w (i + 1) ∧
    (rotation.next (link w (i + 1)) ⟨w, G.symmetric _ _ (adjacent w hw (i + 1))⟩).val =
      link w i

namespace LinkEmbedding

variable {S : SectorIncidence C} {G : InteriorGraph C} (E : LinkEmbedding C S G)

theorem triangle_edge (w : V) (hw : w ∈ C.deepFives) (i : Fin 5)
    (ht : S.sector w i = .triangle) : E.link w (i + 1) ∈ C.neighbors (E.link w i) := by
  rw [← (E.triangular w hw i ht).1]
  exact ((E.rotation.next (E.link w i)).symm ⟨w, G.symmetric _ _ (E.adjacent w hw i)⟩).property

theorem completeAtPayer (w v : V) (hw : w ∈ C.deepFives) (h : w ∈ C.neighbors v)
    (i : Fin 5) (hi : E.link w i = v) (hc : S.Complete w i) :
    (E.rotation.next v ⟨w, h⟩).val ∈ C.neighbors w ∧
      ((E.rotation.next v).symm ⟨w, h⟩).val ∈ C.neighbors w := by
  subst v
  have hprev : (i + 4) + 1 = i := by fin_cases i <;> decide
  have hback := (E.triangular w hw i hc.2).1
  constructor
  · have hforward := (E.triangular w hw (i + 4) hc.1).2
    have transfer (j : Fin 5) (hj : (i + 4) + 1 = j) (h : w ∈ C.neighbors (E.link w j)) :
        (E.rotation.next (E.link w j) ⟨w, h⟩).val = E.link w (i + 4) := by
      subst j
      exact hforward
    rw [transfer i hprev h]
    exact E.adjacent w hw _
  · rw [hback]
    exact E.adjacent w hw _

/-- Splitting is used only at complete sectors. No choice of the initial
spoke is part of this hypothesis. -/
structure SplitRules : Prop where
  noSix : ∀ w ∈ C.deepFives, ∀ i, S.Complete w i → C.degree (E.link w i) ≠ 6
  split : ∀ w ∈ C.deepFives, ∀ i, S.Complete w i →
    (C.degree (E.link w (i + 2)) = 5 ∨ C.degree (E.link w (i + 3)) = 5) →
    SplitContact C (E.link w (i + 4)) (E.link w i) (E.link w (i + 1))

theorem shifted_complete (w : V) (i : Fin 5) (hc : (S.reindex S.shift).Complete w i) :
    S.Complete w (S.shift w i) := by
  exact ⟨by simpa only [SectorIncidence.reindex, S.shift_add] using hc.1, hc.2⟩

/-- Rotate to the unique gap when there is one, then read the discharging
rule on the resulting link. -/
def deepLinks (rules : E.SplitRules) : DeepLinks C (S.reindex S.shift) where
  link w i := E.link w (S.shift w i)
  next := E.rotation.next
  linkInjective := fun w hw => (E.injective w hw).comp (S.shift w).injective
  adjacent := fun w hw i => E.adjacent w hw (S.shift w i)
  triangular := by
    intro w hw i h
    simpa only [S.shift_add] using E.triangle_edge w hw (S.shift w i) h
  singleGap := fun w _ h => S.shifted_single_gap w h
  completeAtPayer := fun v w hw i hi hc =>
    E.completeAtPayer w.val v hw w.property (S.shift w.val i) hi (shifted_complete w.val i hc)
  twiceAroundSeven := E.rotation.no_two_cycle_at_seven G
  noSix := fun w hw i hc => rules.noSix w hw (S.shift w i) (shifted_complete w i hc)
  split := by
    intro w hw i hc hf
    simpa only [S.shift_add] using rules.split w hw (S.shift w i) (shifted_complete w i hc)
      (by simpa only [S.shift_add] using hf)

variable [Fintype O] [Fintype F]

/-- The payment data require only the finite embedded link incidence and the
restrictions at the splitting positions. -/
def charges (rules : E.SplitRules) (minimum : ∀ v, 5 ≤ C.degree v) : C.LocalCharges :=
  (E.deepLinks rules).localCharges G minimum

end LinkEmbedding

end FiveMinus.Discharge
