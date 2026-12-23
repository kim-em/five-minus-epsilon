module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import TauCeti.GroupTheory.Perm.SumCongr

@[expose] public section

/-! A finite rotation system records the cyclic order of the darts at each
vertex. A sphere is a connected map of Euler characteristic two. -/

noncomputable section

namespace FiveMinus.PlaneMap

open Equiv Equiv.Perm TauCeti MulAction
open scoped BigOperators Classical

universe u v

/-- The vertex rotation and the reversal of oriented edges. -/
structure RotationSystem (D : Type u) where
  rot : Perm D
  rev : Perm D
  rev_invol : Function.Involutive rev
  rev_ne : ∀ d, rev d ≠ d

namespace RotationSystem

variable {D : Type u} (M : RotationSystem D)

/-- Follow a dart by the next dart in the rotation at its head. -/
def facePerm : Perm D := M.rot * M.rev

abbrev Vertex := Quotient (SameCycle.setoid M.rot)
abbrev Edge := Quotient (SameCycle.setoid M.rev)
abbrev Face := Quotient (SameCycle.setoid M.facePerm)

def tail (d : D) : M.Vertex := Quotient.mk'' d
def head (d : D) : M.Vertex := M.tail (M.rev d)
def edge (d : D) : M.Edge := Quotient.mk'' d
def face (d : D) : M.Face := Quotient.mk'' d

theorem tail_eq_iff {a b : D} : M.tail a = M.tail b ↔ M.rot.SameCycle a b :=
  Quotient.eq''

theorem edge_eq_iff {a b : D} : M.edge a = M.edge b ↔ M.rev.SameCycle a b :=
  Quotient.eq''

theorem face_eq_iff {a b : D} : M.face a = M.face b ↔ M.facePerm.SameCycle a b :=
  Quotient.eq''

theorem tail_surjective : Function.Surjective M.tail := Quotient.mk''_surjective
theorem edge_surjective : Function.Surjective M.edge := Quotient.mk''_surjective
theorem face_surjective : Function.Surjective M.face := Quotient.mk''_surjective

@[simp] theorem tail_rot (d : D) : M.tail (M.rot d) = M.tail d :=
  M.tail_eq_iff.mpr (show M.rot.SameCycle d (M.rot d) from ⟨1, by simp⟩).symm

@[simp] theorem edge_rev (d : D) : M.edge (M.rev d) = M.edge d :=
  M.edge_eq_iff.mpr (show M.rev.SameCycle d (M.rev d) from ⟨1, by simp⟩).symm

@[simp] theorem face_facePerm (d : D) : M.face (M.facePerm d) = M.face d :=
  M.face_eq_iff.mpr (show M.facePerm.SameCycle d (M.facePerm d) from ⟨1, by simp⟩).symm

@[simp] theorem tail_facePerm (d : D) : M.tail (M.facePerm d) = M.head d :=
  M.tail_rot (M.rev d)

/-- The two sides of an edge are its two directed incidences. -/
def edgeFiber (d : D) : Bool ≃ {a : D // M.edge a = M.edge d} :=
  Equiv.ofBijective (fun b => if b then ⟨M.rev d, M.edge_rev d⟩ else ⟨d, rfl⟩) (by
    have hw := M.rev_ne d
    refine ⟨?_, ?_⟩
    · intro i j h
      have hh := congrArg Subtype.val h
      cases i <;> cases j
      · rfl
      · exact (hw hh.symm).elim
      · exact (hw hh).elim
      · rfl
    · rintro ⟨a, ha⟩
      rcases (M.rev_invol.sameCycle_iff a d).mp (M.edge_eq_iff.mp ha) with h | h
      · exact ⟨false, Subtype.ext h.symm⟩
      · exact ⟨true, Subtype.ext h.symm⟩)

def motion : Subgroup (Perm D) := Subgroup.closure {M.rot, M.rev}

abbrev Component := MulAction.orbitRel.Quotient M.motion D

def component (d : D) : M.Component := Quotient.mk'' d

theorem component_surjective : Function.Surjective M.component := Quotient.mk''_surjective

theorem component_eq_iff {a b : D} : M.component a = M.component b ↔
    ∃ g : M.motion, g • a = b := by
  rw [eq_comm]
  exact Quotient.eq''

theorem component_eq_rev (d : D) : M.component (M.rev d) = M.component d := by
  symm
  exact M.component_eq_iff.mpr ⟨⟨M.rev, Subgroup.subset_closure (by simp)⟩, rfl⟩

theorem component_eq_rot (d : D) : M.component (M.rot d) = M.component d := by
  symm
  exact M.component_eq_iff.mpr ⟨⟨M.rot, Subgroup.subset_closure (by simp)⟩, rfl⟩

@[simp] theorem component_eq_facePerm (d : D) :
    M.component (M.facePerm d) = M.component d :=
  (M.component_eq_rot (M.rev d)).trans (M.component_eq_rev d)

theorem same_component_of_sameFace {a b : D} (h : M.facePerm.SameCycle a b) :
    M.component a = M.component b := by
  obtain ⟨i, rfl⟩ := h
  have hf : M.facePerm ∈ M.motion := Subgroup.mul_mem _
    (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  exact M.component_eq_iff.mpr ⟨⟨M.facePerm ^ i, Subgroup.zpow_mem _ hf i⟩, rfl⟩

theorem same_component_of_sameVertex {a b : D} (h : M.tail a = M.tail b) :
    M.component a = M.component b := by
  obtain ⟨i, rfl⟩ := M.tail_eq_iff.mp h
  have hr : M.rot ∈ M.motion := Subgroup.subset_closure (by simp)
  exact M.component_eq_iff.mpr ⟨⟨M.rot ^ i, Subgroup.zpow_mem _ hr i⟩, rfl⟩

/-- A function constant under rotation and reversal is constant on every component. -/
theorem eq_of_sameComponent {A : Type v} {f : D → A}
    (hrot : ∀ d, f (M.rot d) = f d) (hrev : ∀ d, f (M.rev d) = f d)
    {a b : D} (hab : M.component a = M.component b) : f a = f b := by
  obtain ⟨g, rfl⟩ := M.component_eq_iff.mp hab
  let H : Subgroup (Perm D) :=
    { carrier := {g | ∀ d, f (g d) = f d}
      one_mem' := fun _ => rfl
      mul_mem' := fun h k d => (h _).trans (k d)
      inv_mem' := fun {g} h d => by simpa using (h (g⁻¹ d)).symm }
  have h : M.motion ≤ H := by
    apply (Subgroup.closure_le H).2
    intro g hg
    rcases hg with hg | hg
    · exact (Set.mem_singleton_iff.mp hg).symm ▸ hrot
    · exact (Set.mem_singleton_iff.mp hg).symm ▸ hrev
  exact (h g.property a).symm

def Connected : Prop := ∀ a b : D, M.component a = M.component b

/-- A finite system has one vertex, edge or face per orbit of its corresponding permutation. -/
def vertexCount : ℕ := orbitCount M.rot
def edgeCount : ℕ := orbitCount M.rev
def faceCount : ℕ := orbitCount M.facePerm

def Euler : ℤ := (M.vertexCount : ℤ) - M.edgeCount + M.faceCount

def Sphere : Prop := M.Connected ∧ M.Euler = 2

theorem orbitCount_eq_sum_fibers {A J : Type*} [Fintype A] [Fintype J]
    (p : Perm A) (f : A → J) (hf : ∀ d, f (p d) = f d) :
    orbitCount p = ∑ j, orbitCount (p.subtypePerm (fun d => by rw [hf d]) :
      Perm {d // f d = j}) := by
  simp only [orbitCount_def, ← card_fullCycleType]
  rw [fullCycleType_eq_sum_subtypePerm p f hf, Multiset.card_sum]

section Finite

variable [Fintype D]

instance : Fintype M.Vertex := Quotient.fintype _
instance : Fintype M.Edge := Quotient.fintype _
instance : Fintype M.Face := Quotient.fintype _
instance : Fintype M.Component := Quotient.fintype _

theorem vertexCount_eq : M.vertexCount = Fintype.card M.Vertex := by
  rw [vertexCount, orbitCount_def, Nat.card_eq_fintype_card]
theorem edgeCount_eq : M.edgeCount = Fintype.card M.Edge := by
  rw [edgeCount, orbitCount_def, Nat.card_eq_fintype_card]
theorem faceCount_eq : M.faceCount = Fintype.card M.Face := by
  rw [faceCount, orbitCount_def, Nat.card_eq_fintype_card]

theorem card_darts : Fintype.card D = 2 * M.edgeCount := by
  rw [M.edgeCount_eq, ← Fintype.card_congr (Equiv.sigmaFiberEquiv M.edge), Fintype.card_sigma]
  have h (e : M.Edge) : Fintype.card {d // M.edge d = e} = 2 := by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact (Fintype.card_congr (M.edgeFiber d)).symm
  simp [h, mul_comm]

def perimeter (f : M.Face) : ℕ := Fintype.card {d // M.face d = f}

theorem perimeter_pos (f : M.Face) : 0 < M.perimeter f := by
  obtain ⟨d, rfl⟩ := M.face_surjective f
  exact Fintype.card_pos_iff.mpr ⟨⟨d, rfl⟩⟩

theorem sum_perimeter : ∑ f, M.perimeter f = 2 * M.edgeCount := by
  rw [← M.card_darts]
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv M.face), Fintype.card_sigma]
  rfl

theorem euler_le_twice_components : M.Euler ≤ 2 * (Fintype.card M.Component : ℤ) := by
  have h := M.rot.orbitCount_add_orbitCount_add_orbitCount_mul_le M.rev
  rw [orbitCount_mul_comm M.rev M.rot, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, M.card_darts] at h
  change M.vertexCount + M.edgeCount + M.faceCount ≤
    2 * M.edgeCount + 2 * Fintype.card M.Component at h
  unfold Euler
  omega

theorem euler_le_two (h : M.Connected) : M.Euler ≤ 2 := by
  have hs : Subsingleton M.Component := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := M.component_surjective a
    obtain ⟨y, rfl⟩ := M.component_surjective b
    exact h x y⟩
  have hn := Fintype.card_le_one_iff_subsingleton.mpr hs
  have he := M.euler_le_twice_components
  omega

end Finite

/-- A simple boundary is an orbit at which each tail occurs only once. -/
def SimpleFace (f : M.Face) : Prop :=
  ∀ ⦃d e : D⦄, M.face d = f → M.face e = f → M.tail d = M.tail e → d = e

/-- A marked simple face is viewed as the outside of a disc. -/
structure Disc [Fintype D] where
  sphere : M.Sphere
  outside : M.Face
  simple : M.SimpleFace outside
  length : 3 ≤ M.perimeter outside

end RotationSystem

end FiveMinus.PlaneMap
