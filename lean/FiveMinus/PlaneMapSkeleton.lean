module

public import FiveMinus.PlaneMapGraph
public import TauCeti.GroupTheory.Perm.FirstReturn

@[expose] public section

/-! An edge subgraph inherits its vertex rotations by first return. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm TauCeti
open scoped Classical

universe u v

variable {D : Type u} (M : RotationSystem D)

/-- The darts retained in an edge subgraph are closed under reversal. -/
structure Retained where
  darts : Set D
  rev_mem : ∀ d, M.rev d ∈ darts ↔ d ∈ darts

namespace Retained

variable {M} (S : M.Retained)

/-- Retain the darts of an ordinary edge subgraph. -/
def ofGraph (K : SimpleGraph M.Vertex) : M.Retained where
  darts := {d | K.Adj (M.tail d) (M.head d)}
  rev_mem d := by
    change K.Adj (M.tail (M.rev d)) (M.tail (M.rev (M.rev d))) ↔
      K.Adj (M.tail d) (M.tail (M.rev d))
    rw [M.rev_invol, K.adj_comm]

abbrev Dart := {d : D // d ∈ S.darts}

def split : S.Dart ⊕ {d : D // d ∉ S.darts} ≃ D :=
  Equiv.sumCompl (· ∈ S.darts)

def splitRot : Perm (S.Dart ⊕ {d : D // d ∉ S.darts}) :=
  S.split.symm.permCongr M.rot

variable [Finite D]

def map : RotationSystem S.Dart where
  rot := S.splitRot.firstReturnInl
  rev := M.rev.subtypePerm S.rev_mem
  rev_invol := fun d => Subtype.ext (M.rev_invol d.val)
  rev_ne := fun d h => M.rev_ne d.val (congrArg Subtype.val h)

theorem tail_eq_iff (a b : S.Dart) :
    S.map.tail a = S.map.tail b ↔ M.tail a.val = M.tail b.val := by
  rw [S.map.tail_eq_iff, M.tail_eq_iff]
  change S.splitRot.firstReturnInl.SameCycle a b ↔ M.rot.SameCycle a.val b.val
  rw [S.splitRot.sameCycle_firstReturnInl_iff]
  exact (M.rot.sameCycle_permCongr_iff S.split.symm).trans Iff.rfl

@[simp] theorem rev_val (a : S.Dart) : (S.map.rev a).val = M.rev a.val := rfl

theorem rot_val_of_retained (d : S.Dart) (h : M.rot d.val ∈ S.darts) :
    (S.map.rot d).val = M.rot d.val := by
  let b : S.Dart := ⟨M.rot d.val, h⟩
  have hr : S.splitRot (.inl d) = .inl b := by
    apply S.split.injective
    simp only [splitRot, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      show S.split (.inl d) = d.val from rfl, show S.split (.inl b) = b.val from rfl]
    rfl
  exact congrArg Subtype.val (S.splitRot.firstReturnInl_apply_of_apply_inl hr)

theorem facePerm_val_of_retained (d : S.Dart) (h : M.facePerm d.val ∈ S.darts) :
    (S.map.facePerm d).val = M.facePerm d.val :=
  S.rot_val_of_retained (S.map.rev d) h

theorem head_eq_iff (a b : S.Dart) :
    S.map.head a = S.map.head b ↔ M.head a.val = M.head b.val :=
  S.tail_eq_iff (S.map.rev a) (S.map.rev b)

/-- Labels preserved on steps into discarded darts agree at both predecessors. -/
theorem firstReturn_predecessor {A : Type v} (f : D → A)
    (hf : ∀ d, M.rot d ∉ S.darts → f (M.rot d) = f d) (a : S.Dart) :
    f ((S.map.rot.symm a).val) = f (M.rot.symm a.val) := by
  have hstep (d : S.Dart ⊕ {d : D // d ∉ S.darts}) (b : {d : D // d ∉ S.darts})
      (h : S.splitRot d = .inr b) : f (S.split (.inr b)) = f (S.split d) := by
    have h' : M.rot (S.split d) = b.val := by
      have hh := congrArg S.split h
      simpa only [splitRot, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, split,
        Equiv.sumCompl_apply_inr] using hh
    change f b.val = f (S.split d)
    simpa only [h'] using hf (S.split d) (h'.symm ▸ b.property)
  have h := S.splitRot.apply_inl_firstReturnInl_symm (f := f ∘ S.split) hstep a
  change f ((S.map.rot.symm a).val) = f (S.split (S.splitRot.symm (.inl a))) at h
  have h' : S.split (S.splitRot.symm (.inl a)) = M.rot.symm a.val := by
    apply M.rot.injective
    rw [Equiv.apply_symm_apply]
    calc
      _ = S.split (S.splitRot (S.splitRot.symm (.inl a))) := by
        generalize S.splitRot.symm (.inl a) = t
        simp only [splitRot, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      _ = a.val := congrArg S.split (S.splitRot.apply_symm_apply (.inl a))
  rwa [h'] at h

/-- A retained face stays on one side of any cycle made of retained darts. -/
theorem cut_component_facePerm {I : Type v} [Fintype I] (C : M.Cycle I)
    (included : ∀ i, C.forward i ∈ S.darts) (d : S.Dart) :
    C.cut.component (Sum.inl (S.map.facePerm d).val) = C.cut.component (Sum.inl d.val) := by
  let label (a : D) := C.cut.component (Sum.inl a)
  have step (a : D) (ha : a ∉ S.darts) : label (M.rot a) = label a := by
    have hf : a ∉ Set.range C.forward := fun ⟨i, hi⟩ => ha (hi ▸ included i)
    have hi : a ∉ Set.range C.incoming := fun ⟨i, hi⟩ =>
      ha (hi ▸ (S.rev_mem _).mpr (included (C.next.symm i)))
    unfold label
    rw [← C.cutRot_other' hf hi, C.cut.component_eq_rot]
  let g (a : D) := if a ∈ S.darts then label (M.rot a) else label a
  have fixed (a : D) (ha : M.rot a ∉ S.darts) : g (M.rot a) = g a := by
    unfold g
    rw [ite_eq_right ha]
    by_cases h : a ∈ S.darts
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact step a h
  have he (a : D) : g (M.rot.symm a) = label a := by
    unfold g
    by_cases ha : M.rot.symm a ∈ S.darts
    · rw [ite_eq_left ha, Equiv.apply_symm_apply]
    · rw [ite_eq_right ha]
      simpa only [Equiv.apply_symm_apply] using (step (M.rot.symm a) ha).symm
  have returnLabel (a : S.Dart) : label (S.map.rot a).val = label (M.rot a.val) := by
    have h := S.firstReturn_predecessor g fixed (S.map.rot a)
    rw [Equiv.symm_apply_apply, he] at h
    simpa only [g, ite_eq_left a.property] using h.symm
  change label (S.map.rot (S.map.rev d)).val = label d.val
  rw [returnLabel, S.rev_val]
  have h := C.cut.component_eq_facePerm (.inl d.val)
  rw [C.facePerm_cut, C.cutFace_old] at h
  exact h

theorem cut_component_of_same_face {I : Type v} [Fintype I] (C : M.Cycle I)
    (included : ∀ i, C.forward i ∈ S.darts) {a b : S.Dart}
    (h : S.map.face a = S.map.face b) :
    C.cut.component (Sum.inl a.val) = C.cut.component (Sum.inl b.val) :=
  (S.map.face_eq_iff.mp h).apply_eq_of_apply_eq
    (f := fun d : S.Dart => C.cut.component (Sum.inl d.val)) (S.cut_component_facePerm C included)

def vertexEmbedding : S.map.Vertex ↪ M.Vertex where
  toFun := Quotient.lift (fun d : S.Dart => M.tail d.val) (fun a b h =>
    (S.tail_eq_iff a b).mp (Quotient.sound h))
  inj' := by
    intro a b h
    obtain ⟨x, rfl⟩ := S.map.tail_surjective a
    obtain ⟨y, rfl⟩ := S.map.tail_surjective b
    exact (S.tail_eq_iff x y).mpr h

theorem vertexEmbedding_tail (d : S.Dart) : S.vertexEmbedding (S.map.tail d) = M.tail d.val := rfl

theorem vertexEmbedding_range (v : M.Vertex) :
    v ∈ Set.range S.vertexEmbedding ↔ ∃ d : S.Dart, M.tail d.val = v := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨d, rfl⟩ := S.map.tail_surjective x
    exact ⟨d, S.vertexEmbedding_tail d |>.symm⟩
  · rintro ⟨d, rfl⟩
    exact ⟨S.map.tail d, S.vertexEmbedding_tail d⟩

def vertexHom : S.map.underlyingGraph →g M.underlyingGraph where
  toFun := S.vertexEmbedding
  map_rel' := by
    rintro u v ⟨hne, d, rfl, rfl⟩
    exact ⟨fun h => hne (S.vertexEmbedding.injective h), d.val, rfl, rfl⟩

theorem simpleEdges (hM : M.SimpleEdges) : S.map.SimpleEdges where
  noLoop := fun d h => hM.noLoop d.val ((S.tail_eq_iff d (S.map.rev d)).mp h)
  unique := fun _ _ ht hh => Subtype.ext (hM.unique ((S.tail_eq_iff _ _).mp ht)
    ((S.head_eq_iff _ _).mp hh))

theorem ofGraph_map_eq (K : SimpleGraph M.Vertex) (hK : K ≤ M.underlyingGraph) :
    (map (ofGraph K)).underlyingGraph.map (vertexEmbedding (ofGraph K)) = K := by
  let T := ofGraph K
  ext a b
  constructor
  · rintro ⟨_, x, y, ⟨_, d, ht, hh⟩, hx, hy⟩
    have ha := (congrArg T.vertexEmbedding ht).trans hx
    have hb := (congrArg T.vertexEmbedding hh).trans hy
    change M.tail d.val = a at ha
    change M.head d.val = b at hb
    exact ha ▸ hb ▸ d.property
  · intro hab
    obtain ⟨hne, d, rfl, rfl⟩ := hK hab
    let d' : T.Dart := ⟨d, hab⟩
    have hadj : T.map.underlyingGraph.Adj (T.map.tail d') (T.map.head d') :=
      ⟨fun h => hne (congrArg T.vertexEmbedding h), d', rfl, rfl⟩
    exact ⟨hne, T.map.tail d', T.map.head d', hadj, rfl, rfl⟩

theorem ofGraph_vertex_range (K : SimpleGraph M.Vertex) (hK : K ≤ M.underlyingGraph) :
    Set.range (vertexEmbedding (ofGraph K)) = K.support := by
  ext v
  rw [(ofGraph K).vertexEmbedding_range, SimpleGraph.mem_support]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨M.head d.val, d.property⟩
  · rintro ⟨w, h⟩
    obtain ⟨_, d, hd, hh⟩ := hK h
    have h' : d ∈ (ofGraph K).darts := by
      change K.Adj (M.tail d) (M.head d)
      rwa [hd, hh]
    exact ⟨⟨d, h'⟩, hd⟩

/-- The inherited rotation realizes the graph on the supported vertices. -/
def ofGraphIso (K : SimpleGraph M.Vertex) (hK : K ≤ M.underlyingGraph) :
    (map (ofGraph K)).underlyingGraph ≃g K.induce K.support := by
  let T := ofGraph K
  let toFun (v : T.map.Vertex) : K.support :=
    ⟨T.vertexEmbedding v, by
      rw [← ofGraph_vertex_range K hK]
      exact Set.mem_range_self v⟩
  let e := Equiv.ofBijective toFun (by
    refine ⟨fun a b h => T.vertexEmbedding.injective (congrArg Subtype.val h), ?_⟩
    intro v
    have hv : v.val ∈ Set.range T.vertexEmbedding := by
      rw [ofGraph_vertex_range K hK]
      exact v.property
    obtain ⟨x, hx⟩ := hv
    exact ⟨x, Subtype.ext hx⟩)
  refine ⟨e, ?_⟩
  intro a b
  change K.Adj (T.vertexEmbedding a) (T.vertexEmbedding b) ↔ _
  have eq := congrArg (fun graph : SimpleGraph M.Vertex =>
    graph.Adj (T.vertexEmbedding a) (T.vertexEmbedding b)) (ofGraph_map_eq K hK)
  refine Iff.trans (Iff.of_eq eq.symm) ?_
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    exact (T.vertexEmbedding.injective hx) ▸ (T.vertexEmbedding.injective hy) ▸ hxy
  · exact fun h => ⟨a, b, h, rfl, rfl⟩

variable [Fintype D]

abbrev FaceDarts (f : S.map.Face) := {d : S.Dart // S.map.face d = f}

def faceSuccessor (f : S.map.Face) : Perm (S.FaceDarts f) :=
  S.map.facePerm.subtypePerm (by simp)

omit [Fintype D] in
theorem faceSuccessor_connected (f : S.map.Face) (i j : S.FaceDarts f) :
    (S.faceSuccessor f).SameCycle i j := by
  change (S.map.facePerm.subtypePerm (fun x => by rw [S.map.face_facePerm])).SameCycle i j
  exact sameCycle_subtypePerm.mpr (S.map.face_eq_iff.mp (i.property.trans j.property.symm))

omit [Fintype D] in
theorem faceSuccessor_tail (f : S.map.Face) (i : S.FaceDarts f) :
    S.map.tail (S.faceSuccessor f i).val = S.map.head i.val := S.map.tail_facePerm i.val

omit [Fintype D] in
private theorem eq_of_reverse_face (f : S.map.Face) (hs : S.map.SimpleFace f)
    {i j : S.FaceDarts f} (h : i.val = S.map.rev j.val) : S.faceSuccessor f j = i := by
  apply Subtype.ext
  refine hs (S.faceSuccessor f j).property i.property ?_
  rw [S.faceSuccessor_tail, h]
  rfl

private theorem finite_lt_three_of_two_cycle {I : Type*} [Fintype I]
    (p : Perm I) (connected : ∀ i j, p.SameCycle i j) (i j : I)
    (hi : p i = j) (hj : p j = i) : Fintype.card I < 3 := by
  let mem (k : I) : Prop := k = i ∨ k = j
  have hmem (k : I) : mem (p k) = mem k := by
    apply propext
    change p k = i ∨ p k = j ↔ k = i ∨ k = j
    have e₁ : p k = i ↔ k = j := hj ▸ (p.apply_eq_iff_eq : p k = p j ↔ k = j)
    have e₂ : p k = j ↔ k = i := hi ▸ (p.apply_eq_iff_eq : p k = p i ↔ k = i)
    rw [e₁, e₂, or_comm]
  have cover (k : I) : mem k := ((connected i k).apply_eq_of_apply_eq hmem) ▸ (Or.inl rfl : mem i)
  have hsurj : Function.Surjective (fun b : Bool => if b then i else j) := by
    intro k
    rcases cover k with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have h := Fintype.card_le_of_surjective _ hsurj
  simpa using (show Fintype.card I < Fintype.card Bool + 1 by omega)

def faceCycle (f : S.map.Face) (hs : S.map.SimpleFace f) (hl : 3 ≤ S.map.perimeter f) :
    M.Cycle (S.FaceDarts f) where
  next := S.faceSuccessor f
  next_connected := S.faceSuccessor_connected f
  length := hl
  forward := ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  distinct := by
    intro i j h
    exact Subtype.ext (hs i.property j.property ((S.tail_eq_iff i.val j.val).mpr h))
  path i := ((S.tail_eq_iff (S.map.rev i.val) (S.faceSuccessor f i).val).mp
    (S.faceSuccessor_tail f i).symm)
  noReverse := by
    intro i j h
    have h₁ : i.val = S.map.rev j.val := Subtype.ext h
    have h₂ : j.val = S.map.rev i.val := by rw [h₁, S.map.rev_invol]
    have hlt := finite_lt_three_of_two_cycle (S.faceSuccessor f) (S.faceSuccessor_connected f)
      i j (S.eq_of_reverse_face f hs h₂) (S.eq_of_reverse_face f hs h₁)
    exact (not_lt_of_ge hl) hlt

end Retained

end FiveMinus.PlaneMap.RotationSystem
