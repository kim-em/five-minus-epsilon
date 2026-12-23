module

public import FiveMinus.PlaneMapDisc
public import FiveMinus.PlaneMapGraph

@[expose] public section

/-! Number the outside darts in face order, then number the interior vertices. -/
noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc
open Equiv Equiv.Perm Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

def boundaryDarts := univ.filter fun d => M.face d = P.outside

@[simp] theorem mem_boundaryDarts {d : D} : d ∈ P.boundaryDarts ↔ M.face d = P.outside := by
  simp [boundaryDarts]

theorem card_boundaryDarts : P.boundaryDarts.card = P.rimLength := by
  rw [rimLength, perimeter, Fintype.card_subtype]
  rfl

theorem boundary_cycle : M.facePerm.IsCycleOn (P.boundaryDarts : Set D) := by
  constructor
  · refine ⟨fun x hx => ?_, M.facePerm.injective.injOn, ?_⟩
    · simpa using hx
    intro y hy
    obtain ⟨x, rfl⟩ := M.facePerm.surjective y
    exact ⟨x, by simpa using hy, rfl⟩
  · intro x hx y hy
    exact M.face_eq_iff.mp ((P.mem_boundaryDarts.mp hx).trans (P.mem_boundaryDarts.mp hy).symm)

def first : D := M.face_surjective P.outside |>.choose

theorem first_mem : P.first ∈ P.boundaryDarts :=
  P.mem_boundaryDarts.mpr (M.face_surjective P.outside).choose_spec

def dart : Fin P.rimLength ↪ D where
  toFun i := (M.facePerm ^ i.val) P.first
  inj' := by
    intro i j e
    apply Fin.ext
    apply P.boundary_cycle.injOn_pow_apply P.first_mem _ _ e
    · exact i.isLt.trans_eq P.card_boundaryDarts.symm
    · exact j.isLt.trans_eq P.card_boundaryDarts.symm

theorem dart_face (i : Fin P.rimLength) : M.face (P.dart i) = P.outside :=
  (M.face_eq_iff.mpr (show M.facePerm.SameCycle (P.dart i) P.first from
    (show M.facePerm.SameCycle P.first (P.dart i) from ⟨i.val, by rw [zpow_natCast]; rfl⟩).symm)).trans
      (P.mem_boundaryDarts.mp P.first_mem)

theorem next_dart (i j : Fin P.rimLength) (h : i.val + 1 = j.val) :
    M.facePerm (P.dart i) = P.dart j := by
  change M.facePerm ((M.facePerm ^ i.val) P.first) = (M.facePerm ^ j.val) P.first
  rw [← h, pow_succ', mul_apply]

def boundaryVertex : Fin P.rimLength ↪ M.Vertex where
  toFun i := M.tail (P.dart i)
  inj' := fun i j h => P.dart.injective (P.simple (P.dart_face i) (P.dart_face j) h)


theorem boundary_mem (i : Fin P.rimLength) : P.boundaryVertex i ∈ P.rim :=
  mem_image.mpr ⟨⟨P.dart i, P.dart_face i⟩, mem_univ _, rfl⟩

def interior : Fin P.order ≃ ↥(univ \ P.rim) :=
  (Finset.equivFin _).symm

def number : Fin P.rimLength ⊕ Fin P.order ≃ M.Vertex := by
  let f : Fin P.rimLength ⊕ Fin P.order → M.Vertex :=
    Sum.elim P.boundaryVertex (fun i => (P.interior i).val)
  have h (i : Fin P.rimLength) (j : Fin P.order) :
      P.boundaryVertex i ≠ (P.interior j).val := by
    intro e
    exact (mem_sdiff.mp (P.interior j).property).2 (e ▸ P.boundary_mem i)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (P.boundaryVertex.injective e)
    · exact (h i j e).elim
    · exact (h j i e.symm).elim
    · exact congrArg Sum.inr (P.interior.injective (Subtype.ext e))
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm,
      P.order_add_rimLength, M.vertexCount_eq]

def graph := M.underlyingGraph.comap P.number

theorem graph_adj {i j} (h : P.graph.Adj i j) :
    ∃ d, M.tail d = P.number i ∧ M.head d = P.number j := h.2

end FiveMinus.PlaneMap.RotationSystem.Disc
