module

public import FiveMinus.ChargesCritical

@[expose] public section

/-! Reindex the unchanged face list of a local splitting witness. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Split

open Equiv Finset
open scoped BigOperators

variable {ι κ : Type*} (P : Configuration ι)

def Configuration.reindex (e : ι ≃ κ) : Configuration κ where
  result := P.result
  identified := P.identified
  xSide := P.xSide
  yzSide := P.yzSide
  unchanged := P.unchanged.map e.toEmbedding
  face := P.face ∘ e.symm

theorem Configuration.Valid.reindex {P : Configuration ι} (h : P.Valid) (e : ι ≃ κ) :
    (P.reindex e).Valid where
  identifiedPositive := h.identifiedPositive
  identifiedInduction := h.identifiedInduction
  xEnlarged := h.xEnlarged
  yzEnlarged := h.yzEnlarged
  unchangedInduction := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa [Configuration.reindex] using h.unchangedInduction j hj
  unchangedEuler := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa [Configuration.reindex] using h.unchangedEuler j hj
  orderEq := by simpa [Configuration.reindex, Finset.sum_map] using h.orderEq
  nonBoundaryEdgesEq := by simpa [Configuration.reindex, Finset.sum_map] using h.nonBoundaryEdgesEq
  resultLongFacesEq := by simpa [Configuration.reindex, Finset.sum_map] using h.resultLongFacesEq
  identifiedLongFacesEq := by simpa [Configuration.reindex, Finset.sum_map] using h.identifiedLongFacesEq

def Configuration.Neighborhood.reindex {P : Configuration ι} (h : P.Neighborhood) (e : ι ≃ κ) :
    (P.reindex e).Neighborhood where
  xInside := h.xInside
  yzInteriorFive := h.yzInteriorFive
  xDegree := h.xDegree
  xChords := h.xChords
  xRimContacts := h.xRimContacts
  aRimContacts := h.aRimContacts
  bRimContacts := h.bRimContacts
  xInsideOfSix := h.xInsideOfSix
  xInsideOfOne := h.xInsideOfOne
  xNonempty := h.xNonempty
  xSingleton := h.xSingleton
  yzNonempty := h.yzNonempty
  yzSingleton := h.yzSingleton
  xDegreeOfOne := h.xDegreeOfOne
  rimRepresentatives := h.rimRepresentatives

end FiveMinus.Split

namespace FiveMinus.Discharge

open Split
variable {V O F ι : Type*} [Fintype V] [Fintype O] [Fintype F] [Fintype ι]
  {C : DiscCounts V O F} {a x b : V} {oppositeFive : Prop}

/-- Number the face configuration independently of the chosen vertex names. -/
def SplitWitness.ofConfiguration (p : Configuration ι) (localCounts : p.Neighborhood)
    (valid : p.Valid) (orderEq : p.result.order = Fintype.card V) (scoreEq : p.result.score = C.D)
    (xDegree : localCounts.xDegree = C.degree x) (xContacts : localCounts.xRimContacts = C.contact x)
    (aContacts : localCounts.aRimContacts = C.contact a) (bContacts : localCounts.bRimContacts = C.contact b)
    (opposite : localCounts.yzInteriorFive ↔ oppositeFive) : SplitWitness C a x b oppositeFive where
  count := Fintype.card ι
  config := p.reindex (Fintype.equivFin ι)
  localCounts := localCounts.reindex _
  valid := valid.reindex _
  orderEq := orderEq
  scoreEq := scoreEq
  xDegree := xDegree
  xContacts := xContacts
  aContacts := aContacts
  bContacts := bContacts
  opposite := opposite

end FiveMinus.Discharge
