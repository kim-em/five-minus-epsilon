module

public import FiveMinus.ChargesEmbedding
public import FiveMinus.PlaneMap

@[expose] public section

/-! Cyclic neighbour numberings induced by the dart rotation. -/

set_option autoImplicit false

noncomputable section

namespace FiveMinus.Discharge

open Equiv Equiv.Perm
open PlaneMap
open scoped Classical

variable {α : Type*} [Fintype α]

/-- An orbit of a finite permutation can be numbered starting at any
specified element. -/
def cycleNumberFrom (p : Equiv.Perm α) (hc : p.IsCycleOn Set.univ) (x : α) :
    Fin (Fintype.card α) ≃ α := by
  let h : p.IsCycleOn (Finset.univ : Finset α) := by simpa using hc
  refine Equiv.ofBijective (fun n => (p ^ n.val) x) ⟨?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    apply h.injOn_pow_apply (Finset.mem_univ x) _ _ hab
    · exact a.isLt
    · exact b.isLt
  · intro y
    obtain ⟨n, hn, he⟩ := h.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
    exact ⟨⟨n, by simpa using hn⟩, he⟩

theorem cycleNumberFrom_next (p : Equiv.Perm α) (hc : p.IsCycleOn Set.univ)
    (x : α) (i : Fin (Fintype.card α)) :
    p (cycleNumberFrom p hc x i) = cycleNumberFrom p hc x (advance i) := by
  let h : p.IsCycleOn (Finset.univ : Finset α) := by simpa using hc
  change p ((p ^ i.val) x) = (p ^ ((i.val + 1) % Fintype.card α)) x
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (h.pow_apply_eq_pow_apply (Finset.mem_univ x)).mpr
  change (i.val + 1) % Finset.univ.card = ((i.val + 1) % Fintype.card α) % Finset.univ.card
  simp

def cycleNumber (p : Equiv.Perm α) (hc : p.IsCycleOn Set.univ) :
    Fin (Fintype.card α) ≃ α := by
  classical
  by_cases h : Nonempty α
  · exact cycleNumberFrom p hc (Classical.choice h)
  · haveI := not_nonempty_iff.mp h
    haveI : IsEmpty (Fin (Fintype.card α)) := by simp
    exact Equiv.equivOfIsEmpty _ _

theorem cycleNumber_next (p : Equiv.Perm α) (hc : p.IsCycleOn Set.univ)
    (i : Fin (Fintype.card α)) : p (cycleNumber p hc i) = cycleNumber p hc (advance i) := by
  have h : Nonempty α := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  simpa only [cycleNumber, dite_eq_left h] using cycleNumberFrom_next p hc (Classical.choice h) i

namespace MapNeighbors

variable {D : Type*} {V O F : Type*}
variable {C : DiscCounts V O F} {M : RotationSystem D}

/-- Identifying darts by their two distinct endpoints links the induced
rotation system to the interior neighbour sets. -/
structure Identification (C : DiscCounts V O F) (M : RotationSystem D) where
  vertex : M.Vertex ≃ V
  atVertex : ∀ v, {d // vertex (M.tail d) = v} ≃ InteriorNeighbor C v
  headEq : ∀ v (d : {d // vertex (M.tail d) = v}), (atVertex v d).val = vertex (M.head d.val)

namespace Identification

variable (J : Identification C M)

theorem rot_mem (v : V) (d : D) :
    J.vertex (M.tail (M.rot d)) = v ↔ J.vertex (M.tail d) = v := by simp

def dartRotation (v : V) : Equiv.Perm {d // J.vertex (M.tail d) = v} :=
  M.rot.subtypePerm (J.rot_mem v)

theorem dartRotation_cyclic (v : V) : (J.dartRotation v).IsCycleOn Set.univ := by
  have hc : (M.rot).IsCycleOn {d | J.vertex (M.tail d) = v} := by
    refine ⟨M.rot.bijOn (fun d => ?_), ?_⟩
    · exact J.rot_mem v d
    · intro a ha b hb
      exact M.tail_eq_iff.mp (J.vertex.injective (ha.trans hb.symm))
  exact hc.subtypePerm

/-- Every interior edge is followed by the next dart with the same tail. -/
def neighborRotation (v : V) : Equiv.Perm (InteriorNeighbor C v) :=
  (J.atVertex v).symm.trans ((J.dartRotation v).trans (J.atVertex v))

theorem neighborRotation_apply (v : V) (d : {d // J.vertex (M.tail d) = v}) :
    J.neighborRotation v (J.atVertex v d) = J.atVertex v (J.dartRotation v d) := by
  simp [neighborRotation]

theorem neighborRotation_symm_apply (v : V) (d : {d // J.vertex (M.tail d) = v}) :
    (J.neighborRotation v).symm (J.atVertex v d) = J.atVertex v ((J.dartRotation v).symm d) := by
  simp [neighborRotation]

theorem neighborRotation_cyclic (v : V) : (J.neighborRotation v).IsCycleOn Set.univ := by
  have h := J.dartRotation_cyclic v
  constructor
  · exact (J.neighborRotation v).bijOn (by simp)
  · intro x _ y _
    obtain ⟨d, rfl⟩ := (J.atVertex v).surjective x
    obtain ⟨e, rfl⟩ := (J.atVertex v).surjective y
    have hd : (J.dartRotation v).SameCycle d e := h.2 (Set.mem_univ d) (Set.mem_univ e)
    obtain ⟨n, hn⟩ := hd
    refine ⟨n, ?_⟩
    change (((J.atVertex v).permCongrHom (J.dartRotation v)) ^ n) (J.atVertex v d) = _
    rw [← map_zpow]
    simp [Equiv.permCongrHom, hn]

def rotation (v : V) : Fin (C.neighbors v).card ≃ InteriorNeighbor C v :=
  (finCongr (Fintype.card_coe (C.neighbors v)).symm).trans
    (cycleNumber (J.neighborRotation v) (J.neighborRotation_cyclic v))

def interiorRotation : InteriorRotation C where
  next := J.neighborRotation
  number := J.rotation
  next_number := by
    intro v i
    have h : finCongr (Fintype.card_coe (C.neighbors v)).symm (advance i) =
        advance (finCongr (Fintype.card_coe (C.neighbors v)).symm i) := by
      apply Fin.ext
      simp [advance, Fintype.card_coe]
    simp only [rotation, Equiv.trans_apply, h]
    exact cycleNumber_next _ _ _

end Identification
end MapNeighbors

end FiveMinus.Discharge
