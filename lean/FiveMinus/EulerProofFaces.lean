module

public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Topology.Bornology.Basic
public import TauCeti.Topology.ConnectedComponents

@[expose] public section

/-! Counting complementary components when an arc is removed from a planar closed set. -/

noncomputable section
open Set Function

namespace FiveMinus

/-- Faces of a closed planar set are the components of its complement. -/
abbrev TraceFace (K : Set ℂ) := ConnectedComponents ↥Kᶜ

def traceFaceMap {K T : Set ℂ} (h : T ⊆ K) : TraceFace K → TraceFace T :=
  (continuous_subtypeVal.subtype_mk (fun x : (Kᶜ : Set ℂ) => compl_subset_compl.mpr h x.2) :
    Continuous (fun x : (Kᶜ : Set ℂ) => (⟨x.val, compl_subset_compl.mpr h x.2⟩ :
      (Tᶜ : Set ℂ)))).connectedComponentsMap

theorem traceFaceMap_eq_of_same_component {K T : Set ℂ} (h : T ⊆ K)
    {x y : ℂ} (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ) (hxy : y ∈ connectedComponentIn Tᶜ x) :
    traceFaceMap h (ConnectedComponents.mk ⟨x, hx⟩) =
      traceFaceMap h (ConnectedComponents.mk ⟨y, hy⟩) := by
  symm
  exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hxy

theorem traceFaceMap_same_component {K T : Set ℂ} (h : T ⊆ K)
    {x y : ℂ} (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ)
    (hxy : traceFaceMap h (ConnectedComponents.mk ⟨x, hx⟩) =
      traceFaceMap h (ConnectedComponents.mk ⟨y, hy⟩)) : y ∈ connectedComponentIn Tᶜ x :=
  ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hxy.symm

/-- A component of the complement is incident to an open edge if its closure meets that edge. -/
def TraceIncident {K : Set ℂ} (E : Set ℂ) (f : TraceFace K) : Prop :=
  (E ∩ closure f.carrierIn).Nonempty

theorem traceIncident_same_parent {E K T : Set ℂ} (h : T ⊆ K) (hT : IsClosed T)
    (hE : IsPreconnected E) (hET : E ⊆ Tᶜ) {f g : TraceFace K}
    (hf : TraceIncident E f) (hg : TraceIncident E g) :
    traceFaceMap h f = traceFaceMap h g := by
  obtain ⟨x, hxE, hxf⟩ := hf
  obtain ⟨y, hyE, hyg⟩ := hg
  let C := connectedComponentIn Tᶜ x
  have hCo : IsOpen C := hT.isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn (hET hxE)
  have hyC : y ∈ C := hE.subset_connectedComponentIn hxE hET hyE
  obtain ⟨a, haC, haf⟩ := mem_closure_iff.mp hxf C hCo hxC
  obtain ⟨b, hbC, hbg⟩ := mem_closure_iff.mp hyg C hCo hyC
  obtain ⟨ha, rfl⟩ := ConnectedComponents.mem_carrierIn_iff.mp haf
  obtain ⟨hb, rfl⟩ := ConnectedComponents.mem_carrierIn_iff.mp hbg
  apply traceFaceMap_eq_of_same_component h ha hb
  exact connectedComponentIn_eq haC ▸ hbC

/-- The same components on each side of a union determine the component of its complement
when the two closed sets have a preconnected intersection. -/
theorem traceFace_union_injective {J T : Set ℂ} (hJ : IsCompact J) (hT : IsCompact T)
    (hJT : IsPreconnected (J ∩ T)) {a b : TraceFace (J ∪ T)}
    (h₁ : traceFaceMap subset_union_left a = traceFaceMap subset_union_left b)
    (h₂ : traceFaceMap subset_union_right a = traceFaceMap subset_union_right b) : a = b := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  symm
  exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr <|
    TauCeti.janiszewski hJ.isClosed hT.isClosed hJ.isBounded hT.isBounded hJT
      (traceFaceMap_same_component subset_union_left x.2 y.2 h₁)
      (traceFaceMap_same_component subset_union_right x.2 y.2 h₂)

/-- Along an open edge on a Jordan curve, at most one incident face lies on each side. -/
theorem traceIncident_le_two {J T E : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hT : IsCompact T) (hJT : IsPreconnected (J ∩ T)) (hE : IsPreconnected E)
    (hET : E ⊆ Tᶜ) :
    Finite {f : TraceFace (J ∪ T) // TraceIncident E f} ∧
      Nat.card {f : TraceFace (J ∪ T) // TraceIncident E f} ≤ 2 := by
  let F := {f : TraceFace (J ∪ T) // TraceIncident E f}
  let m : F → TraceFace J := fun a => traceFaceMap subset_union_left a.val
  have hm : Injective m := by
    intro a b hab
    apply Subtype.ext
    exact traceFace_union_injective hJ.isCompact hT hJT hab
      (traceIncident_same_parent subset_union_right hT.isClosed hE hET a.property b.property)
  have h2 := hJ.natCard_connectedComponents_compl_eq_two
  have hfin := Nat.finite_of_card_ne_zero (h2.trans_ne (by decide))
  exact ⟨Finite.of_injective m hm, h2 ▸ Nat.card_le_card_of_injective m hm⟩

/-- Once the closure of a face meets an open connected part of the Jordan curve that
avoids the other closed set, it contains that entire part in its frontier. -/
theorem traceIncident_subset_frontier {J T E : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hT : IsCompact T) (hJT : IsPreconnected (J ∩ T)) (hE : IsPreconnected E)
    (hEJ : E ⊆ J) (hET : E ⊆ Tᶜ) {f : TraceFace (J ∪ T)} (hf : TraceIncident E f) :
    E ⊆ frontier f.carrierIn := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
  obtain ⟨p, hp, hcl⟩ := hf
  let C := connectedComponentIn Tᶜ p
  have hCo : IsOpen C := hT.isClosed.isOpen_compl.connectedComponentIn
  have hpC : p ∈ C := mem_connectedComponentIn (hET hp)
  have hEC : E ⊆ C := hE.subset_connectedComponentIn hp hET
  obtain ⟨a, haC, haf⟩ := mem_closure_iff.mp hcl C hCo hpC
  have haT : a ∈ connectedComponentIn Tᶜ x.val := by
    have hax : a ∈ connectedComponentIn (J ∪ T)ᶜ x.val := by
      rw [← ConnectedComponents.carrierIn_mk x]
      exact haf
    exact connectedComponentIn_mono _ (compl_subset_compl.mpr subset_union_right) hax
  have hCeq : C = connectedComponentIn Tᶜ x.val := calc
    C = connectedComponentIn Tᶜ a := connectedComponentIn_eq haC
    _ = _ := (connectedComponentIn_eq haT).symm
  intro z hz
  refine ⟨mem_closure_iff.mpr ?_, ?_⟩
  · intro U hU hzU
    have hxJ : x.val ∉ J := fun h => x.2 (.inl h)
    obtain ⟨b, ⟨hbU, hbC⟩, hbJ⟩ := mem_closure_iff.mp
      (hJ.subset_closure_connectedComponentIn hxJ (hEJ hz)) (U ∩ C) (hU.inter hCo)
      ⟨hzU, hEC hz⟩
    refine ⟨b, hbU, ?_⟩
    rw [ConnectedComponents.carrierIn_mk]
    exact TauCeti.janiszewski hJ.isClosed hT.isClosed hJ.isCompact.isBounded hT.isBounded
      hJT hbJ (hCeq ▸ hbC)
  · intro hi
    exact (ConnectedComponents.carrierIn_subset _ (interior_subset hi)) (.inl (hEJ hz))

theorem traceFaceMap_surjective_of_jordan {J T : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hT : IsClosed T) :
    Surjective (traceFaceMap (K := J ∪ T) (T := T) subset_union_right) := by
  intro f
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
  by_cases hx : x.val ∈ J
  · obtain ⟨z, hz⟩ := hJ.isCompact.isBounded.nonempty_compl
    have hcl := hJ.subset_closure_connectedComponentIn hz hx
    obtain ⟨y, hyT, hyJ⟩ := mem_closure_iff.mp hcl _ hT.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn x.property)
    have hy : y ∈ (J ∪ T)ᶜ := by
      rw [compl_union]
      exact ⟨connectedComponentIn_subset _ _ hyJ, connectedComponentIn_subset _ _ hyT⟩
    exact ⟨ConnectedComponents.mk ⟨y, hy⟩,
      ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hyT⟩
  · exact ⟨ConnectedComponents.mk ⟨x.val, by
      rw [compl_union]
      exact ⟨hx, x.property⟩⟩, rfl⟩

/-- If a point of the Jordan curve lies outside the remaining closed set, deletion joins
two faces which were on different sides of the curve. -/
theorem traceFaceMap_not_injective_of_jordan {J T : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hT : IsClosed T) (hJT : (J \ T).Nonempty) :
    ¬ Injective (traceFaceMap (K := J ∪ T) (T := T) subset_union_right) := by
  obtain ⟨p, hpJ, hpT⟩ := hJT
  obtain ⟨f, g, hfg, _⟩ := Nat.card_eq_two_iff.mp hJ.natCard_connectedComponents_compl_eq_two
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe g
  let C := connectedComponentIn Tᶜ p
  have hCo : IsOpen C := hT.isOpen_compl.connectedComponentIn
  obtain ⟨a, haC, hax⟩ := mem_closure_iff.mp (hJ.subset_closure_connectedComponentIn x.2 hpJ)
    C hCo (mem_connectedComponentIn hpT)
  obtain ⟨b, hbC, hby⟩ := mem_closure_iff.mp (hJ.subset_closure_connectedComponentIn y.2 hpJ)
    C hCo (mem_connectedComponentIn hpT)
  have ha : a ∈ (J ∪ T)ᶜ := by
    rw [compl_union]
    exact ⟨connectedComponentIn_subset _ _ hax, connectedComponentIn_subset _ _ haC⟩
  have hb : b ∈ (J ∪ T)ᶜ := by
    rw [compl_union]
    exact ⟨connectedComponentIn_subset _ _ hby, connectedComponentIn_subset _ _ hbC⟩
  intro hi
  have hab := hi (traceFaceMap_eq_of_same_component subset_union_right ha hb
    (connectedComponentIn_eq haC ▸ hbC))
  have hJab := congrArg (traceFaceMap (T := J) subset_union_left) hab
  exact hfg ((ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hax).symm.trans
    (hJab.trans (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hby)))

theorem isPreconnected_compl_union {S T : Set ℂ} (hS : IsCompact S) (hT : IsCompact T)
    (hST : IsPreconnected (S ∩ T)) (hcS : IsPreconnected Sᶜ) (hcT : IsPreconnected Tᶜ) :
    IsPreconnected (S ∪ T)ᶜ := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hxS : x ∈ Sᶜ := fun hxS => hx (.inl hxS)
  have hxT : x ∈ Tᶜ := fun hxT => hx (.inr hxT)
  have hyS : y ∈ Sᶜ := fun hyS => hy (.inl hyS)
  have hyT : y ∈ Tᶜ := fun hyT => hy (.inr hyT)
  refine ⟨connectedComponentIn (S ∪ T)ᶜ x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  exact TauCeti.janiszewski hS.isClosed hT.isClosed hS.isBounded hT.isBounded hST
    (hcS.subset_connectedComponentIn hxS Subset.rfl hyS)
    (hcT.subset_connectedComponentIn hxT Subset.rfl hyT)

theorem traceFaceMap_injective_of_split {S T U : Set ℂ} (hS : IsCompact S) (hT : IsCompact T)
    (hU : IsCompact U) (hST : IsPreconnected (S ∩ T)) (hSU : IsPreconnected ((S ∪ T) ∩ U))
    (hcS : IsPreconnected Sᶜ) :
    Injective (traceFaceMap (K := S ∪ (T ∪ U)) (T := T ∪ U) subset_union_right) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  have hxy := traceFaceMap_same_component subset_union_right x.2 y.2 hab
  have hxyT := connectedComponentIn_mono x.val (compl_subset_compl.mpr subset_union_left) hxy
  have hxyU := connectedComponentIn_mono x.val (compl_subset_compl.mpr subset_union_right) hxy
  have hxS : x.val ∈ Sᶜ := fun h => x.2 (.inl h)
  have hyS : y.val ∈ Sᶜ := fun h => y.2 (.inl h)
  have hxyS := hcS.subset_connectedComponentIn hxS Subset.rfl hyS
  have hxyST := TauCeti.janiszewski hS.isClosed hT.isClosed hS.isBounded hT.isBounded hST hxyS hxyT
  have hxySTU := TauCeti.janiszewski (hS.union hT).isClosed hU.isClosed (hS.union hT).isBounded
    hU.isBounded hSU hxyST hxyU
  exact (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr (by
    simpa only [union_assoc] using hxySTU)).symm

end FiveMinus
