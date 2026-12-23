module

public import FiveMinus.FlatSite
public import FiveMinus.ChargesMap
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The two six-valent centres orient all ten triangular faces of the flat patch. -/

namespace FiveMinus.PlaneMap.RotationSystem.FlatSite

open Equiv Equiv.Perm Certificate

/-- The internal adjacency relation of the certificate's patch. -/
def PatchAdj (i j : Fin 10) : Prop := (i, j) ∈ patchEdges ∨ (j, i) ∈ patchEdges

instance (i j : Fin 10) : Decidable (PatchAdj i j) :=
  inferInstanceAs (Decidable ((i, j) ∈ patchEdges ∨ (j, i) ∈ patchEdges))

theorem patchAdj_symm {i j : Fin 10} (h : PatchAdj i j) : PatchAdj j i := h.elim Or.inr Or.inl

/-- Internal heads of the certificate ports, in the reference direction of rotation. -/
def internalPortHead : Fin 10 → Fin 6 → Option (Fin 10) :=
  ![![some 1, some 9, some 7, none, none, none],
    ![some 0, none, none, none, some 2, some 9],
    ![some 1, none, none, some 3, some 8, some 9],
    ![some 2, none, none, none, some 4, some 8],
    ![some 3, none, none, none, some 5, some 8],
    ![some 4, none, none, none, some 6, some 8],
    ![some 5, none, none, some 7, some 9, some 8],
    ![some 0, some 9, some 6, none, none, none],
    ![some 2, some 3, some 4, some 5, some 6, some 9],
    ![some 0, some 1, some 2, some 8, some 6, some 7]]

theorem port_adj (i : Fin 10) (n : Fin 6) (j : Fin 10) :
    internalPortHead i n = some j → PatchAdj i j := by
  revert i n j
  decide +kernel

/-- Reflect the boundary cycle while keeping the two centres fixed. -/
def reflection : Perm (Fin 10) :=
  ⟨![0, 7, 6, 5, 4, 3, 2, 1, 8, 9], ![0, 7, 6, 5, 4, 3, 2, 1, 8, 9],
    by decide, by decide⟩

private theorem reflection_adj : ∀ i j, PatchAdj (reflection i) (reflection j) ↔ PatchAdj i j := by
  decide +kernel

private def center (b : Bool) : Fin 10 := if b then 9 else 8

private def link (b : Bool) : Fin 6 → Fin 10 :=
  if b then ![0, 1, 2, 8, 6, 7] else ![2, 3, 4, 5, 6, 9]

private theorem link_inj (b : Bool) : Function.Injective (link b) := by
  revert b
  decide +kernel

private theorem link_adj : ∀ b i, PatchAdj (center b) (link b i) := by
  decide +kernel

private theorem link_neighbor : ∀ b i j, PatchAdj (link b j) (link b i) → j = i + 1 ∨ j = i - 1 := by
  decide +kernel

private def centerTriangle (a b c : Fin 10) : Prop :=
  ∃ q : Bool, ∃ i : Fin 6, a = link q i ∧ b = center q ∧ c = link q (i + 1)

private instance (a b c : Fin 10) : Decidable (centerTriangle a b c) :=
  inferInstanceAs (Decidable (∃ q : Bool, ∃ i : Fin 6,
    a = link q i ∧ b = center q ∧ c = link q (i + 1)))

private def coreTriangle (a b c : Fin 10) : Prop :=
  centerTriangle a b c ∨ centerTriangle b c a ∨ centerTriangle c a b

private instance (a b c : Fin 10) : Decidable (coreTriangle a b c) :=
  inferInstanceAs (Decidable (centerTriangle a b c ∨ centerTriangle b c a ∨ centerTriangle c a b))

private theorem port_triangle : ∀ (i : Fin 10) (n : Fin 6),
    (internalPortHead i n).isSome → (internalPortHead i (n + 1)).isSome →
    coreTriangle ((internalPortHead i n).getD 0) i ((internalPortHead i (n + 1)).getD 0) := by
  decide +kernel

private theorem port_reflection : ∀ (i : Fin 10) (n : Fin 6),
    (internalPortHead i n).isSome → (internalPortHead i (n + 1)).isSome →
    coreTriangle (reflection ((internalPortHead i (n + 1)).getD 0)) (reflection i)
      (reflection ((internalPortHead i n).getD 0)) := by
  decide +kernel

noncomputable section

open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

/-- Reverse the orientation of the numbered core without changing its image. -/
def mirror (S : FlatSite P) : FlatSite P where
  core := reflection.toEmbedding.trans S.core
  off i := S.off (reflection i)

theorem mirror_range (S : FlatSite P) : Set.range S.mirror.core = Set.range S.core := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨reflection i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨reflection.symm i, congrArg S.core (reflection.apply_symm_apply i)⟩

/-- The local hypotheses on the core sites in the original disc. -/
structure CoreData (S : FlatSite P) : Prop where
  simple : M.SimpleEdges
  internal : ∀ i j, M.underlyingGraph.Adj (S.core i) (S.core j) ↔ PatchAdj i j
  degree : ∀ i, Fintype.card {d // M.tail d = S.core i} = 6
  triangles : ∀ i d, M.tail d = S.core i → M.perimeter (M.face d) = 3

namespace CoreData

variable {S : FlatSite P} (A : S.CoreData)

include A in
theorem mirror : S.mirror.CoreData where
  simple := A.simple
  internal i j := (A.internal (reflection i) (reflection j)).trans (reflection_adj i j)
  degree i := A.degree (reflection i)
  triangles i d h := A.triangles (reflection i) d h

/-- The dart specified by the directed internal edge. Its value on nonedges is arbitrary. -/
def dart (i j : Fin 10) : D :=
  if h : PatchAdj i j then ((A.internal i j).mpr h).2.choose
  else P.dart ⟨0, Nat.zero_lt_of_lt P.length⟩

theorem tail {i j} (h : PatchAdj i j) : M.tail (A.dart i j) = S.core i := by
  rw [dart, dite_eq_left h]
  exact ((A.internal i j).mpr h).2.choose_spec.1

theorem head {i j} (h : PatchAdj i j) : M.head (A.dart i j) = S.core j := by
  rw [dart, dite_eq_left h]
  exact ((A.internal i j).mpr h).2.choose_spec.2

include A in
theorem adj_of_dart {i j : Fin 10} {d : D} (ht : M.tail d = S.core i) (hh : M.head d = S.core j) :
    PatchAdj i j :=
  (A.internal i j).mp ⟨fun e => A.simple.noLoop d (ht.trans (e.trans hh.symm)), d, ht, hh⟩

theorem eq_dart {i j : Fin 10} {d : D} (ht : M.tail d = S.core i) (hh : M.head d = S.core j) :
    d = A.dart i j := by
  have h := A.adj_of_dart ht hh
  exact A.simple.unique (ht.trans (A.tail h).symm) (hh.trans (A.head h).symm)

theorem rev_dart {i j} (h : PatchAdj i j) : M.rev (A.dart i j) = A.dart j i :=
  A.eq_dart (A.head h) ((congrArg M.tail (M.rev_invol _)).trans (A.tail h))

theorem mirror_dart {i j} (h : PatchAdj i j) :
    A.mirror.dart i j = A.dart (reflection i) (reflection j) :=
  A.eq_dart (A.mirror.tail h) (A.mirror.head h)
  
private def rotAt (v : M.Vertex) : Perm {d // M.tail d = v} :=
  M.rot.subtypePerm (by simp)

omit [Fintype D] in
private theorem rotAt_cyclic (v : M.Vertex) : (rotAt v).IsCycleOn Set.univ := by
  have h : M.rot.IsCycleOn {d | M.tail d = v} := by
    refine ⟨M.rot.bijOn (by simp), ?_⟩
    intro a ha b hb
    exact M.tail_eq_iff.mp (ha.trans hb.symm)
  exact h.subtypePerm

private def centerDarts (b : Bool) : Fin 6 ≃ {d // M.tail d = S.core (center b)} :=
  Equiv.ofBijective (fun i => ⟨A.dart (center b) (link b i), A.tail (link_adj b i)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h =>
      link_inj b (S.core.injective ((A.head (link_adj b i)).symm.trans
        ((congrArg (fun d => M.head d.val) h).trans (A.head (link_adj b j))))),
      (Fintype.card_fin 6).trans (A.degree (center b)).symm⟩)

private def centerNext (b : Bool) : Perm (Fin 6) :=
  ((A.centerDarts b).trans (rotAt (S.core (center b)))).trans (A.centerDarts b).symm

private theorem centerNext_rot (b : Bool) (i : Fin 6) :
    M.rot (A.dart (center b) (link b i)) = A.dart (center b) (link b (A.centerNext b i)) := by
  have h := (A.centerDarts b).apply_symm_apply (rotAt (S.core (center b)) (A.centerDarts b i))
  exact (congrArg Subtype.val h).symm

private theorem center_link_adjacent (b : Bool) (i : Fin 6) :
    PatchAdj (link b (A.centerNext b i)) (link b i) := by
  let d := A.dart (center b) (link b i)
  let e := A.dart (center b) (link b (A.centerNext b i))
  have hrot : M.rot d = e := A.centerNext_rot b i
  have hre : M.facePerm (M.rev d) = e :=
    (congrArg M.rot (M.rev_invol d)).trans hrot
  have htri := Discharge.MapNeighbors.FaceCycles.triangle_return M e (A.triangles _ e (A.tail (link_adj b _)))
  have third : M.facePerm (M.facePerm e) = M.rev d :=
    M.facePerm.injective (htri.trans hre.symm)
  apply A.adj_of_dart (d := M.facePerm e)
  · exact (M.tail_facePerm e).trans (A.head (link_adj b _))
  · exact ((M.tail_facePerm (M.facePerm e)).symm.trans (congrArg M.tail third)).trans
      (A.head (link_adj b i))

private theorem center_no_backtrack (b : Bool) (i : Fin 6) : A.centerNext b (A.centerNext b i) ≠ i := by
  intro h
  let v := S.core (center b)
  let x := A.centerDarts b i
  let p := rotAt v
  have he (j : Fin 6) : A.centerDarts b (A.centerNext b j) = p (A.centerDarts b j) :=
    (A.centerDarts b).apply_symm_apply _
  have hfix : p (p x) = x := by
    change p (p (A.centerDarts b i)) = _
    rw [← he i, ← he, h]
  have hc : p.IsCycleOn (Finset.univ : Finset {d // M.tail d = v}) := by
    simpa using rotAt_cyclic v
  have hpow : (p ^ (0 : ℕ)) x = (p ^ (2 : ℕ)) x := by
    rw [pow_zero, one_apply, pow_two, Equiv.Perm.mul_apply, hfix]
  have hcard : (Finset.univ : Finset {d // M.tail d = v}).card = 6 :=
    (Finset.card_univ).trans (A.degree (center b))
  have hbad : (0 : ℕ) = 2 := hc.injOn_pow_apply (Finset.mem_univ x)
    (by rw [hcard]; decide) (by rw [hcard]; decide) hpow
  omega

private theorem six_directions (f : Fin 6 → Fin 6)
    (step : ∀ i, f i = i + 1 ∨ f i = i - 1) (noBack : ∀ i, f (f i) ≠ i) :
    (∀ i, f i = i + 1) ∨ (∀ i, f i = i - 1) := by
  have forward {i : Fin 6} (h : f i = i + 1) : f (i + 1) = (i + 1) + 1 := by
    rcases step (i + 1) with h' | h'
    · exact h'
    · exact (noBack i ((congrArg f h).trans (h'.trans (add_sub_cancel_right i 1)))).elim
  have backward {i : Fin 6} (h : f i = i - 1) : f (i - 1) = (i - 1) - 1 := by
    rcases step (i - 1) with h' | h'
    · exact (noBack i ((congrArg f h).trans (h'.trans (sub_add_cancel i 1)))).elim
    · exact h'
  rcases step 0 with h0 | h0
  · left
    have h1 := forward h0
    have h2 := forward h1
    have h3 := forward h2
    have h4 := forward h3
    have h5 := forward h4
    intro i
    fin_cases i <;> assumption
  · right
    have h5 := backward h0
    have h4 := backward h5
    have h3 := backward h4
    have h2 := backward h3
    have h1 := backward h2
    intro i
    fin_cases i <;> assumption

private theorem center_directions (b : Bool) :
    (∀ i, A.centerNext b i = i + 1) ∨ (∀ i, A.centerNext b i = i - 1) :=
  six_directions (A.centerNext b) (fun i => link_neighbor b i _ (A.center_link_adjacent b i))
    (A.center_no_backtrack b)

/-- An ordered triangular face, expressed by its three directed internal edges. -/
private structure Oriented (A : S.CoreData) (a b c : Fin 10) : Prop where
  ab : PatchAdj a b
  bc : PatchAdj b c
  ca : PatchAdj c a
  first : M.facePerm (A.dart a b) = A.dart b c
  second : M.facePerm (A.dart b c) = A.dart c a
  third : M.facePerm (A.dart c a) = A.dart a b

private theorem Oriented.cycle {a b c} (h : A.Oriented a b c) : A.Oriented b c a :=
  ⟨h.bc, h.ca, h.ab, h.second, h.third, h.first⟩

private theorem Oriented.rotation {a b c} (h : A.Oriented a b c) :
    M.rot (A.dart b a) = A.dart b c := by
  have e := h.first
  change M.rot (M.rev (A.dart a b)) = A.dart b c at e
  rwa [A.rev_dart h.ab] at e

private theorem oriented_of_rotation {a b c} (ab : PatchAdj b a) (bc : PatchAdj b c)
    (rot : M.rot (A.dart b a) = A.dart b c) : A.Oriented a b c := by
  have first : M.facePerm (A.dart a b) = A.dart b c := by
    change M.rot (M.rev (A.dart a b)) = A.dart b c
    rwa [A.rev_dart (patchAdj_symm ab)]
  have close := Discharge.MapNeighbors.FaceCycles.triangle_return M (A.dart a b)
    (A.triangles a _ (A.tail (patchAdj_symm ab)))
  rw [first] at close
  have ht : M.tail (M.facePerm (A.dart b c)) = S.core c :=
    (M.tail_facePerm _).trans (A.head bc)
  have hh : M.head (M.facePerm (A.dart b c)) = S.core a :=
    ((M.tail_facePerm _).symm.trans (congrArg M.tail close)).trans (A.tail (patchAdj_symm ab))
  have second := A.eq_dart ht hh
  refine ⟨patchAdj_symm ab, bc, A.adj_of_dart ht hh, first, second, ?_⟩
  rw [← second]
  exact close

private theorem center_orientation :
    (∀ b i, A.centerNext b i = i + 1) ∨ (∀ b i, A.centerNext b i = i - 1) := by
  rcases A.center_directions false with h8 | h8 <;>
    rcases A.center_directions true with h9 | h9
  · left
    intro b
    cases b
    · exact h8
    · exact h9
  · have r8 := A.centerNext_rot false 5
    rw [h8] at r8
    change M.rot (A.dart 8 9) = A.dart 8 2 at r8
    have t := A.oriented_of_rotation (link_adj false 5) (link_adj false 0) r8
    have r9 := (t.cycle.cycle).rotation
    have r9' := A.centerNext_rot true 2
    rw [h9] at r9'
    change M.rot (A.dart 9 2) = A.dart 9 1 at r9'
    change M.rot (A.dart 9 2) = A.dart 9 8 at r9
    have bad := S.core.injective ((A.head (j := 1) (link_adj true 1)).symm.trans
      ((congrArg M.head (r9'.symm.trans r9)).trans (A.head (link_adj true 3))))
    exact ((by decide : (1 : Fin 10) ≠ 8) bad).elim
  · have r8 := A.centerNext_rot false 0
    rw [h8] at r8
    change M.rot (A.dart 8 2) = A.dart 8 9 at r8
    have t := A.oriented_of_rotation (link_adj false 0) (link_adj false 5) r8
    have r9 := t.cycle.rotation
    have r9' := A.centerNext_rot true 3
    rw [h9] at r9'
    change M.rot (A.dart 9 8) = A.dart 9 6 at r9'
    change M.rot (A.dart 9 8) = A.dart 9 2 at r9
    have bad := S.core.injective ((A.head (j := 6) (link_adj true 4)).symm.trans
      ((congrArg M.head (r9'.symm.trans r9)).trans (A.head (link_adj true 2))))
    exact ((by decide : (6 : Fin 10) ≠ 2) bad).elim
  · right
    intro b
    cases b
    · exact h8
    · exact h9

private theorem forward_faces (direct : ∀ b i, A.centerNext b i = i + 1)
    {a b c} (h : coreTriangle a b c) : A.Oriented a b c := by
  have go {a b c} (h : centerTriangle a b c) : A.Oriented a b c := by
    rcases h with ⟨q, i, rfl, rfl, rfl⟩
    exact A.oriented_of_rotation (link_adj q i) (link_adj q (i + 1))
      ((A.centerNext_rot q i).trans (congrArg (fun j => A.dart (center q) (link q j)) (direct q i)))
  rcases h with h | h | h
  · exact go h
  · exact (go h).cycle.cycle
  · exact (go h).cycle

private theorem backward_faces (direct : ∀ b i, A.centerNext b i = i - 1)
    {a b c} (h : coreTriangle a b c) : A.Oriented c b a := by
  have go {a b c} (h : centerTriangle a b c) : A.Oriented c b a := by
    rcases h with ⟨q, i, rfl, rfl, rfl⟩
    have step := A.centerNext_rot q (i + 1)
    rw [direct, add_sub_cancel_right] at step
    exact A.oriented_of_rotation (link_adj q (i + 1)) (link_adj q i) step
  rcases h with h | h | h
  · exact go h
  · exact (go h).cycle
  · exact (go h).cycle.cycle

end CoreData

/-- The core darts and their consecutive steps in the reference rotation order. -/
structure Fan (S : FlatSite P) where
  data : S.CoreData
  rotate : ∀ i n a b, internalPortHead i n = some a → internalPortHead i (n + 1) = some b →
    M.rot (data.dart i a) = data.dart i b

namespace Fan

variable {S : FlatSite P} (F : S.Fan)

abbrev dart := F.data.dart

theorem tail {i j} (h : PatchAdj i j) : M.tail (F.dart i j) = S.core i := F.data.tail h

theorem head {i j} (h : PatchAdj i j) : M.head (F.dart i j) = S.core j := F.data.head h

end Fan

/-- One of the two orientations of the numbered core agrees with the certificate. -/
theorem orientedFan {S : FlatSite P} (A : S.CoreData) :
    ∃ T : FlatSite P, Set.range T.core = Set.range S.core ∧ Nonempty T.Fan := by
  rcases A.center_orientation with forward | backward
  · refine ⟨S, rfl, ⟨A, ?_⟩⟩
    intro i n a b ha hb
    have h := port_triangle i n
    rw [ha, hb] at h
    exact (A.forward_faces forward (h rfl rfl)).rotation
  · refine ⟨S.mirror, S.mirror_range, ⟨A.mirror, ?_⟩⟩
    intro i n a b ha hb
    have h := port_reflection i n
    rw [ha, hb] at h
    rw [A.mirror_dart (port_adj i n a ha), A.mirror_dart (port_adj i (n + 1) b hb)]
    exact (A.backward_faces backward (h rfl rfl)).rotation

end

end FiveMinus.PlaneMap.RotationSystem.FlatSite
