module

public import FiveMinus.RetentionDisc

@[expose] public section

/-! Count the rim, interior, and contact edges of a chordless disc. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc

open Equiv Equiv.Perm Finset
open scoped Classical BigOperators

universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

/-- An edge whose two endpoints are on the rim belongs to the rim walk. -/
def NoRimChords : Prop :=
  ∀ d, M.tail d ∈ P.rim → M.head d ∈ P.rim →
    M.face d = P.outside ∨ M.face (M.rev d) = P.outside

private theorem outside_reverse_ne {d : D} (hf : M.face d = P.outside) :
    M.face (M.rev d) ≠ P.outside := by
  intro hr
  have first := P.simple ((M.face_facePerm d).trans hf) hr (M.tail_facePerm d)
  have second := P.simple ((M.face_facePerm (M.rev d)).trans hr) hf
    ((M.tail_facePerm (M.rev d)).trans (congrArg M.tail (M.rev_invol d)))
  have hpow : (M.facePerm ^ (0 : ℕ)) d = (M.facePerm ^ (2 : ℕ)) d := by
    rw [pow_zero, Perm.one_apply, pow_two, Perm.mul_apply, first, second]
  have h3 : 3 ≤ P.boundaryDarts.card := P.card_boundaryDarts.symm ▸ P.length
  have bad := P.boundary_cycle.injOn_pow_apply (P.mem_boundaryDarts.mpr hf)
    (show 0 < P.boundaryDarts.card by omega) (show 2 < P.boundaryDarts.card by omega) hpow
  omega

private abbrev RimDart := {d : D // M.tail d ∈ P.rim ∧ M.head d ∈ P.rim}
private abbrev ToRim := {d : D // M.tail d ∉ P.rim ∧ M.head d ∈ P.rim}
private abbrev FromRim := {d : D // M.tail d ∈ P.rim ∧ M.head d ∉ P.rim}

private theorem outsideDart_head {d : D} (h : M.face d = P.outside) : M.head d ∈ P.rim :=
  M.tail_facePerm d ▸ P.tail_rim ((M.face_facePerm d).trans h)

private def rimDartEquiv (chordless : P.NoRimChords) :
    ↥P.boundaryDarts ⊕ ↥P.boundaryDarts ≃ P.RimDart := by
  let f : ↥P.boundaryDarts ⊕ ↥P.boundaryDarts → P.RimDart
    | .inl d => ⟨d.val,P.tail_rim (P.mem_boundaryDarts.mp d.property),
        P.outsideDart_head (P.mem_boundaryDarts.mp d.property)⟩
    | .inr d => ⟨M.rev d.val,P.outsideDart_head (P.mem_boundaryDarts.mp d.property),
        (show M.head (M.rev d.val) = M.tail d.val from congrArg M.tail (M.rev_invol d.val)).symm ▸
          P.tail_rim (P.mem_boundaryDarts.mp d.property)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : P.RimDart → D) h))
    · have he : a.val = M.rev b.val := congrArg (Subtype.val : P.RimDart → D) h
      exact (P.outside_reverse_ne (P.mem_boundaryDarts.mp b.property)
        (he ▸ P.mem_boundaryDarts.mp a.property)).elim
    · have he : M.rev a.val = b.val := congrArg (Subtype.val : P.RimDart → D) h
      exact (P.outside_reverse_ne (P.mem_boundaryDarts.mp a.property)
        (he.symm ▸ P.mem_boundaryDarts.mp b.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (M.rev.injective (congrArg (Subtype.val : P.RimDart → D) h)))
  · rintro ⟨d,hd,he⟩
    rcases chordless d hd he with h | h
    · exact ⟨.inl ⟨d,P.mem_boundaryDarts.mpr h⟩,rfl⟩
    · exact ⟨.inr ⟨M.rev d,P.mem_boundaryDarts.mpr h⟩,Subtype.ext (M.rev_invol d)⟩

private def crossDartRev : P.ToRim ≃ P.FromRim where
  toFun d := ⟨M.rev d.val,d.property.2, by
    change M.tail (M.rev (M.rev d.val)) ∉ P.rim
    rw [M.rev_invol]
    exact d.property.1⟩
  invFun d := ⟨M.rev d.val,d.property.2, by
    change M.tail (M.rev (M.rev d.val)) ∈ P.rim
    rw [M.rev_invol]
    exact d.property.1⟩
  left_inv d := Subtype.ext (M.rev_invol d.val)
  right_inv d := Subtype.ext (M.rev_invol d.val)

private theorem head_rim_of_missing {d : D} (ht : M.tail d ∉ P.rim)
    (he : d ∉ P.core.darts) : M.head d ∈ P.rim :=
  Classical.byContradiction fun h => he ⟨ht,h⟩

private def toRimEquiv (hs : M.SimpleEdges) :
    (Σ i : Fin P.order, ↥(P.pins i)) ≃ P.ToRim := by
  let f (x : Σ i : Fin P.order, ↥(P.pins i)) : P.ToRim :=
    let d := P.pinnedDarts hs x.1 x.2
    have ht := d.property.1.symm ▸ P.number_off x.1
    ⟨d.val, ht, P.head_rim_of_missing ht d.property.2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have d : (P.pinnedDarts hs i a).val = (P.pinnedDarts hs j b).val := congrArg Subtype.val h
    have eq : i = j := Sum.inr.inj (P.number.injective
      ((P.pinnedDarts hs i a).property.1.symm.trans
        ((congrArg M.tail d).trans (P.pinnedDarts hs j b).property.1)))
    subst j
    have e := (P.pinnedDarts hs i).injective (Subtype.ext d)
    rw [e]
  · rintro ⟨d,ht,hh⟩
    obtain ⟨i,hi⟩ := P.number.surjective (M.tail d)
    cases i with
    | inl j => exact (ht (hi ▸ P.boundary_mem j)).elim
    | inr i =>
      let a : {x : D // M.tail x = P.number (.inr i) ∧ x ∉ P.core.darts} :=
        ⟨d,hi.symm,fun h => h.2 hh⟩
      refine ⟨⟨i,(P.pinnedDarts hs i).symm a⟩,Subtype.ext ?_⟩
      change (P.pinnedDarts hs i ((P.pinnedDarts hs i).symm a)).val = d
      exact congrArg Subtype.val ((P.pinnedDarts hs i).apply_symm_apply a)

private theorem card_partition {A : Type*} [Finite A] (p : A → Prop) :
    Nat.card A = Nat.card {a // p a} + Nat.card {a // ¬p a} := by
  simpa only [Nat.card_sum] using (Nat.card_congr (Equiv.sumCompl p)).symm

private theorem card_subtype_partition (p q : D → Prop) :
    Nat.card {a : D // p a} =
      Nat.card {a : D // p a ∧ q a} + Nat.card {a : D // p a ∧ ¬q a} := by
  let e (r : D → Prop) : {a : {x : D // p x} // r a.val} ≃ {a : D // p a ∧ r a} :=
    ⟨fun a => ⟨a.val.val,a.val.property,a.property⟩, fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [card_partition (fun a : {d : D // p d} => q a.val), Nat.card_congr (e q),
    Nat.card_congr (e (fun d => ¬ q d))]

/-- Each contact is counted from its interior endpoint. -/
theorem edgeCount_add_contacts (hs : M.SimpleEdges) (chordless : P.NoRimChords) :
    M.edgeCount = P.rimLength + P.core.map.edgeCount + ∑ i, (P.pins i).card := by
  have split := card_partition (fun d : D => M.tail d ∈ P.rim)
  rw [card_subtype_partition (fun d => M.tail d ∈ P.rim) (fun d => M.head d ∈ P.rim),
    card_subtype_partition (fun d => M.tail d ∉ P.rim) (fun d => M.head d ∈ P.rim)] at split
  change Nat.card D = (Nat.card P.RimDart + Nat.card P.FromRim) +
    (Nat.card P.ToRim + Nat.card P.core.Dart) at split
  have rimCard : Nat.card P.RimDart = P.rimLength + P.rimLength := by
    rw [← Nat.card_congr (P.rimDartEquiv chordless), Nat.card_sum,
      (Nat.card_eq_fintype_card : Nat.card ↥P.boundaryDarts = Fintype.card ↥P.boundaryDarts),
      Fintype.card_coe, P.card_boundaryDarts]
  have allCard : Nat.card D = 2 * M.edgeCount := Nat.card_eq_fintype_card.trans M.card_darts
  have coreCard : Nat.card P.core.Dart = 2 * P.core.map.edgeCount :=
    Nat.card_eq_fintype_card.trans P.core.map.card_darts
  have contacts : Nat.card P.ToRim = ∑ i, (P.pins i).card := by
    rw [← Nat.card_congr (P.toRimEquiv hs), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_coe]
  rw [allCard, rimCard, ← Nat.card_congr P.crossDartRev, coreCard, contacts] at split
  omega

end FiveMinus.PlaneMap.RotationSystem.Disc
