module

public import FiveMinus.PlaneMap
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TauCeti.GroupTheory.Perm.Basic

@[expose] public section

/-! Rotation systems whose darts and vertices are those of a simple graph. -/

noncomputable section

namespace FiveMinus.PlaneMap

open Equiv Equiv.Perm SimpleGraph Function
open scoped Classical BigOperators

universe u

variable {V : Type u}

/-- One cyclic permutation of the outgoing darts at each nonisolated vertex. -/
structure DartRotation (G : SimpleGraph V) where
  rot : Perm G.Dart
  sameCycle_iff : ∀ a b : G.Dart, rot.SameCycle a b ↔ a.fst = b.fst

namespace DartRotation

variable {G : SimpleGraph V} (R : DartRotation G)

def map : RotationSystem G.Dart where
  rot := R.rot
  rev := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  rev_invol := Dart.symm_involutive
  rev_ne := Dart.symm_ne

@[simp] theorem map_rot : R.map.rot = R.rot := rfl

@[simp] theorem map_rev (d : G.Dart) : R.map.rev d = d.symm := rfl

theorem tail_eq_iff {a b : G.Dart} : R.map.tail a = R.map.tail b ↔ a.fst = b.fst :=
  R.map.tail_eq_iff.trans (R.sameCycle_iff a b)

@[simp] theorem rot_fst (d : G.Dart) : (R.rot d).fst = d.fst :=
  R.tail_eq_iff.mp (R.map.tail_rot d)

@[simp] theorem facePerm_fst (d : G.Dart) : (R.map.facePerm d).fst = d.snd :=
  R.rot_fst d.symm

def vertexVal (v : R.map.Vertex) : V :=
  Quotient.liftOn' v (fun d => d.fst) (fun a b h => (R.sameCycle_iff a b).mp h)

@[simp] theorem vertexVal_tail (d : G.Dart) : R.vertexVal (R.map.tail d) = d.fst := rfl

@[simp] theorem vertexVal_head (d : G.Dart) : R.vertexVal (R.map.head d) = d.snd := rfl

theorem vertexVal_injective : Injective R.vertexVal := by
  intro a b hab
  obtain ⟨x, rfl⟩ := R.map.tail_surjective a
  obtain ⟨y, rfl⟩ := R.map.tail_surjective b
  exact R.tail_eq_iff.mpr hab

def vertexEquiv (nonisolated : ∀ v : V, ∃ w, G.Adj v w) : R.map.Vertex ≃ V :=
  Equiv.ofBijective R.vertexVal ⟨R.vertexVal_injective, fun v => by
    obtain ⟨w, hw⟩ := nonisolated v
    exact ⟨R.map.tail ⟨(v, w), hw⟩, rfl⟩⟩

@[simp] theorem vertexEquiv_tail (nonisolated : ∀ v : V, ∃ w, G.Adj v w) (d : G.Dart) :
    R.vertexEquiv nonisolated (R.map.tail d) = d.fst := rfl

@[simp] theorem vertexEquiv_head (nonisolated : ∀ v : V, ∃ w, G.Adj v w) (d : G.Dart) :
    R.vertexEquiv nonisolated (R.map.head d) = d.snd := rfl

theorem edge_eq_iff {a b : G.Dart} : R.map.edge a = R.map.edge b ↔ a.edge = b.edge := by
  rw [R.map.edge_eq_iff, R.map.rev_invol.sameCycle_iff, dart_edge_eq_iff]
  simp

def edgeVal (e : R.map.Edge) : G.edgeSet :=
  Quotient.liftOn' e (fun d => ⟨d.edge, d.edge_mem⟩)
    (fun _ _ h => Subtype.ext (R.edge_eq_iff.mp (R.map.edge_eq_iff.mpr h)))

@[simp] theorem edgeVal_edge (d : G.Dart) : (R.edgeVal (R.map.edge d)).val = d.edge := rfl

def edgeEquiv : R.map.Edge ≃ G.edgeSet := Equiv.ofBijective R.edgeVal (by
  constructor
  · intro e f h
    obtain ⟨a, rfl⟩ := R.map.edge_surjective e
    obtain ⟨b, rfl⟩ := R.map.edge_surjective f
    exact R.edge_eq_iff.mpr (congrArg Subtype.val h)
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨R.map.edge ⟨(a, b), h⟩, rfl⟩)

theorem component_eq_of_fst_eq {a b : G.Dart} (h : a.fst = b.fst) :
    R.map.component a = R.map.component b := by
  obtain ⟨i, rfl⟩ := (R.sameCycle_iff a b).mpr h
  exact R.map.component_eq_iff.mpr ⟨⟨R.rot ^ i, Subgroup.zpow_mem _
    (Subgroup.subset_closure (Or.inl rfl)) i⟩, rfl⟩

theorem component_eq_of_walk {u v : V} (w : G.Walk u v) {a b : G.Dart}
    (ha : a.fst = u) (hb : b.fst = v) : R.map.component a = R.map.component b := by
  induction w generalizing a b with
  | nil => exact R.component_eq_of_fst_eq (ha.trans hb.symm)
  | @cons x y z h w ih =>
    let d : G.Dart := ⟨(x, y), h⟩
    exact (R.component_eq_of_fst_eq (b := d) ha).trans
      ((R.map.component_eq_rev d).symm.trans (ih (a := d.symm) rfl hb))

theorem connected (h : G.Preconnected) : R.map.Connected := by
  intro a b
  obtain ⟨w⟩ := h a.fst b.fst
  exact R.component_eq_of_walk w rfl rfl

section Finite

variable [Fintype V]

theorem vertexCount (nonisolated : ∀ v : V, ∃ w, G.Adj v w) : R.map.vertexCount = Fintype.card V := by
  rw [R.map.vertexCount_eq]
  exact Fintype.card_congr (R.vertexEquiv nonisolated)

theorem edgeCount : R.map.edgeCount = G.edgeFinset.card := by
  rw [R.map.edgeCount_eq, Fintype.card_congr R.edgeEquiv, G.edgeFinset_card]

theorem perimeter_eq_minimalPeriod (d : G.Dart) :
    R.map.perimeter (R.map.face d) = minimalPeriod R.map.facePerm d := by
  rw [← R.map.facePerm.ncard_setOf_sameCycle, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun a => R.map.face_eq_iff.trans sameCycle_comm)

theorem no_fixed_rot (degree : ∀ v : V, 2 ≤ G.degree v) (d : G.Dart) : R.rot d ≠ d := by
  intro h
  have hm := (G.card_neighborFinset_eq_degree d.fst).trans_ge (degree d.fst)
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp hm
  have unique (w : V) (hw : w ∈ G.neighborFinset d.fst) : w = d.snd := by
    let a : G.Dart := ⟨(d.fst, w), G.mem_neighborFinset _ _ |>.mp hw⟩
    have hcycle := (R.sameCycle_iff d a).mpr rfl
    obtain ⟨i, hi⟩ := hcycle
    have hf := IsFixedPt.perm_zpow (show IsFixedPt R.rot d from h) i
    exact congrArg (fun d : G.Dart => d.snd) (hi.symm.trans hf)
  exact hxy ((unique x hx).trans (unique y hy).symm)

omit [Fintype V] in
theorem facePerm_ne (d : G.Dart) : R.map.facePerm d ≠ d := fun h =>
  d.snd_ne_fst ((R.facePerm_fst d).symm.trans (congrArg (fun d : G.Dart => d.fst) h))

theorem facePerm_twice_ne (degree : ∀ v : V, 2 ≤ G.degree v) (d : G.Dart) :
    R.map.facePerm (R.map.facePerm d) ≠ d := by
  intro h
  have hsnd : (R.map.facePerm d).snd = d.fst :=
    (R.facePerm_fst (R.map.facePerm d)).symm.trans (congrArg (fun d : G.Dart => d.fst) h)
  have hrev : R.map.facePerm d = d.symm := Dart.ext _ _ (Prod.ext (R.facePerm_fst d) hsnd)
  exact R.no_fixed_rot degree d.symm hrev

theorem perimeter_ge_three (degree : ∀ v : V, 2 ≤ G.degree v) (f : R.map.Face) :
    3 ≤ R.map.perimeter f := by
  obtain ⟨d, rfl⟩ := R.map.face_surjective f
  have h₀ := R.map.perimeter_pos (R.map.face d)
  rw [R.perimeter_eq_minimalPeriod] at h₀ ⊢
  have h := isPeriodicPt_minimalPeriod R.map.facePerm d
  by_contra! less
  have hsmall : minimalPeriod R.map.facePerm d = 1 ∨ minimalPeriod R.map.facePerm d = 2 := by omega
  rcases hsmall with one | two
  · apply R.facePerm_ne d
    simpa [one, IsPeriodicPt, IsFixedPt] using h
  · apply R.facePerm_twice_ne degree d
    simpa [two, IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply'] using h

theorem simpleFace_of_perimeter_three {f : R.map.Face} (length : R.map.perimeter f = 3) :
    R.map.SimpleFace f := by
  intro a b ha hb ht
  have per : minimalPeriod R.map.facePerm a = 3 := (R.perimeter_eq_minimalPeriod a).symm.trans (ha ▸ length)
  have hperiod := isPeriodicPt_minimalPeriod R.map.facePerm a
  have three : R.map.facePerm (R.map.facePerm (R.map.facePerm a)) = a := by
    simpa [per, IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply'] using hperiod
  have sameFace : R.map.face b = R.map.face a := hb.trans ha.symm
  obtain ⟨j, hj⟩ := ((R.map.face_eq_iff.mp sameFace).symm).exists_nat_pow_eq
  let i := j % 3
  have hiter : (R.map.facePerm ^ i) a = b := by
    rw [coe_pow, show i = j % minimalPeriod R.map.facePerm a by simp [i, per],
      iterate_mod_minimalPeriod_eq, ← coe_pow, hj]
  have hi : i < 3 := Nat.mod_lt _ (by decide)
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have fstEq := R.tail_eq_iff.mp ht
  rcases hcases with zero | one | two
  · simpa [zero] using hiter
  · rw [one, pow_one] at hiter
    have hbs : b.fst = a.snd := (congrArg (fun d : G.Dart => d.fst) hiter).symm.trans (R.facePerm_fst a)
    exact (a.fst_ne_snd (fstEq.trans hbs)).elim
  · have two : R.map.facePerm (R.map.facePerm a) = b := by simpa [two, pow_succ] using hiter
    have ha' : R.map.facePerm b = a := by rwa [← two]
    have hs : b.snd = a.fst := (R.facePerm_fst b).symm.trans (congrArg (fun d : G.Dart => d.fst) ha')
    exact (b.fst_ne_snd (fstEq.symm.trans hs.symm)).elim

theorem triangular_of_sphere_of_edgeCount (sphere : R.map.Sphere)
    (nonisolated : ∀ v : V, ∃ w, G.Adj v w) (degree : ∀ v : V, 2 ≤ G.degree v)
    (edges : G.edgeFinset.card + 6 = 3 * Fintype.card V) :
    ∀ f : R.map.Face, R.map.perimeter f = 3 := by
  have euler := sphere.2
  rw [RotationSystem.Euler, R.vertexCount nonisolated, R.edgeCount, R.map.faceCount_eq] at euler
  have edgeEuler : (G.edgeFinset.card : ℤ) + 6 = 3 * (Fintype.card V : ℤ) := by exact_mod_cast edges
  have faceEuler : 3 * Fintype.card R.map.Face = 2 * G.edgeFinset.card := by
    exact_mod_cast (show (3 : ℤ) * (Fintype.card R.map.Face : ℤ) = 2 * (G.edgeFinset.card : ℤ) by omega)
  have sum := R.map.sum_perimeter
  rw [R.edgeCount] at sum
  have total : ∑ f : R.map.Face, (R.map.perimeter f - 3) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun f _ => R.perimeter_ge_three degree f), sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simpa [mul_comm] using Nat.sub_eq_zero_of_le faceEuler.ge
  intro f
  have hf : R.map.perimeter f - 3 ≤ 0 := total ▸ Finset.single_le_sum (f := fun f => R.map.perimeter f - 3)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  exact le_antisymm (by omega) (R.perimeter_ge_three degree f)

end Finite

end DartRotation

/-- A triangular spherical rotation of a graph, on its own darts. -/
structure SphericalTriangulation (G : SimpleGraph V) [Fintype V] extends DartRotation G where
  nonisolated : ∀ v : V, ∃ w, G.Adj v w
  sphere : toDartRotation.map.Sphere
  triangles : ∀ f : toDartRotation.map.Face, toDartRotation.map.perimeter f = 3

end FiveMinus.PlaneMap
