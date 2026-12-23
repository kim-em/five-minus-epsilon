module

public import FiveMinus.FlatFan
public import FiveMinus.FlatPortCycle
public import FiveMinus.FlatPorts

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.FlatSite
open Certificate Certificate.FlatPatchMap
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

theorem core_slot : ∀ (i : Fin 10) (n : Fin 6) (j : Fin 10),
    portHead i n = .inr j → internalPortHead i n = some j := by decide +kernel

namespace Fan
variable {S : FlatSite P} (F : S.Fan)

def startDart (i : Fin 10) : {d // M.tail d = S.core i} :=
  ⟨F.dart i (fanStart_internal i).choose,F.tail
    (port_adj _ _ _ (core_slot _ _ _ (fanStart_internal i).choose_spec))⟩

def ordered (i : Fin 10) : Fin 6 ≃ {d // M.tail d = S.core i} :=
  phaseDarts _ (F.data.degree i) (F.startDart i) (fanStart i)

theorem next (i : Fin 10) (n : Fin 6) :
    M.rot (F.ordered i n).val = (F.ordered i (n+1)).val :=
  phaseDarts_rotate _ _ _ _ n

theorem initial (i : Fin 10) (j : Fin 10) (h : portHead i (fanStart i) = .inr j) :
    (F.ordered i (fanStart i)).val = F.dart i j := by
  rw [ordered, phaseDarts_base]
  exact congrArg (F.dart i) (Sum.inr.inj ((fanStart_internal i).choose_spec.symm.trans h))

theorem ordered_internal (i : Fin 10) (n : Fin 6) (j : Fin 10)
    (h : portHead i (n + fanStart i) = .inr j) :
    (F.ordered i (n + fanStart i)).val = F.dart i j := by
  induction n using Fin.induction generalizing j with
  | zero =>
    rw [zero_add] at h ⊢
    exact F.initial i j h
  | succ n ih =>
    obtain ⟨a,ha⟩ := fan_predecessor i n j h
    have e : n.succ + fanStart i = n.castSucc + fanStart i + 1 := by
      rw [add_right_comm (n.castSucc : Fin 6), show n.castSucc + 1 = n.succ by fin_cases n <;> decide]
    rw [e] at h ⊢
    rw [← F.next, ih a ha]
    exact F.rotate _ _ _ _ (core_slot _ _ _ ha) (core_slot _ _ _ h)

def ports : S.Ports where
  simple := F.data.simple
  dart := F.ordered
  rotate := F.next
  internal := by
    intro i n j h
    obtain ⟨a,rfl⟩ := (Equiv.addRight (fanStart i)).surjective n
    rw [show (Equiv.addRight (fanStart i)) a = a + fanStart i from rfl]
    rw [F.ordered_internal i a j h]
    exact F.head (port_adj _ _ _ (core_slot _ _ _ h))
  edges := F.data.internal
  triangle := F.data.triangles
end Fan

theorem hasExposure (S : FlatSite P) (hs : M.SimpleEdges)
    (internal : ∀ i j, M.underlyingGraph.Adj (S.core i) (S.core j) ↔
      (i,j) ∈ patchEdges ∨ (j,i) ∈ patchEdges)
    (degree : ∀ i, Fintype.card {d // M.tail d = S.core i} = 6)
    (triangle : ∀ i d, M.tail d = S.core i → M.perimeter (M.face d) = 3) :
    ∃ T : FlatSite P, Nonempty T.Exposure := by
  obtain ⟨T,_,⟨F⟩⟩ := orientedFan (S := S) ⟨hs,internal,degree,triangle⟩
  exact ⟨T,⟨F.ports.exposure⟩⟩
end FiveMinus.PlaneMap.RotationSystem.FlatSite
