module

public import FiveMinus.FlatPortsReference
public import FiveMinus.ChargesRotation

@[expose] public section

/-! Start the cyclic numbering at the first internal spoke of each fan.
The remaining internal spokes form a consecutive prefix in this order. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm Discharge Certificate.FlatPatchMap
open scoped Classical
universe u

def fanStart : Fin 10 → Fin 6 := ![0,4,3,4,4,4,3,0,0,0]

theorem fanStart_internal : ∀ i, ∃ j, portHead i (fanStart i) = .inr j := by decide +kernel

theorem fan_predecessor : ∀ i (n : Fin 5) j,
    portHead i (n.succ + fanStart i) = .inr j →
      ∃ a, portHead i (n.castSucc + fanStart i) = .inr a := by decide +kernel

variable {D : Type u} [Fintype D] {M : RotationSystem D}
    (v : M.Vertex) (deg : Fintype.card {d // M.tail d = v} = 6)
    (x : {d // M.tail d = v}) (s : Fin 6)

def starRot (v : M.Vertex) : Perm {d // M.tail d = v} :=
  M.rot.subtypePerm (by simp)

omit [Fintype D] in
theorem starRotCycle (v : M.Vertex) : (starRot v).IsCycleOn Set.univ := by
  have h : M.rot.IsCycleOn {d | M.tail d = v} := by
    refine ⟨M.rot.bijOn (by simp), ?_⟩
    intro a ha b hb
    exact M.tail_eq_iff.mp (ha.trans hb.symm)
  exact h.subtypePerm

def phaseDarts (deg : Fintype.card {d // M.tail d = v} = 6)
    (x : {d // M.tail d = v}) (s : Fin 6) : Fin 6 ≃ {d // M.tail d = v} :=
  ((Equiv.addRight s).symm.trans (finCongr deg.symm)).trans
    (cycleNumberFrom _ (starRotCycle v) x)

theorem phaseDarts_base : phaseDarts v deg x s s = x := by
  change (starRot v ^ ((Equiv.addRight s).symm s).val) x = _
  have h : (Equiv.addRight s).symm s = 0 := by
    apply (Equiv.addRight s).injective
    rw [Equiv.apply_symm_apply]
    exact (zero_add s).symm
  rw [h,Fin.val_zero,pow_zero]
  rfl

theorem phaseDarts_rotate (i : Fin 6) :
    M.rot (phaseDarts v deg x s i).val = (phaseDarts v deg x s (i+1)).val := by
  have h : (Equiv.addRight s).symm (i+1) = (Equiv.addRight s).symm i + 1 := by
    apply (Equiv.addRight s).injective
    rw [Equiv.apply_symm_apply]
    change i + 1 = (Equiv.addRight s).symm i + 1 + s
    rw [add_right_comm]
    exact congrArg (· + 1) ((Equiv.addRight s).apply_symm_apply i).symm
  have e : finCongr deg.symm ((Equiv.addRight s).symm (i+1)) =
      advance (finCongr deg.symm ((Equiv.addRight s).symm i)) := by
    rw [h]
    apply Fin.ext
    simp [advance, Fin.val_add, deg]
  simp only [phaseDarts,Equiv.trans_apply,e]
  exact congrArg Subtype.val (cycleNumberFrom_next _ (starRotCycle v) x (finCongr deg.symm ((Equiv.addRight s).symm i)))
end FiveMinus.PlaneMap.RotationSystem
