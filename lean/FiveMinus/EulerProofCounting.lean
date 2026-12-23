module

public import FiveMinus.EulerProofBridge
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! The lower and upper bounds on the number of faces of a plane drawing. -/

noncomputable section
open Set Function FiveMinus

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} [Finite V] {G : SimpleGraph V} (d : PlaneDrawing G)

private theorem rank_complex_gt_one : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  exact Cardinal.one_lt_two

private theorem isPreconnected_compl_union_finite {K P : Set ℂ} (hK : IsCompact K)
    (hc : IsPreconnected Kᶜ) (hP : P.Finite) : IsPreconnected (K ∪ P)ᶜ := by
  induction P, hP using Set.Finite.induction_on with
  | empty => simpa only [union_empty] using hc
  | @insert p P hp hP ih =>
    rw [← singleton_union, union_left_comm]
    apply isPreconnected_compl_union isCompact_singleton (hK.union hP.isCompact)
    · exact (subsingleton_of_subset_singleton inter_subset_left).isPreconnected
    · exact ((finite_singleton p).countable.isConnected_compl_of_one_lt_rank
        rank_complex_gt_one).isPreconnected
    · exact ih

omit [Finite V] in
private theorem edgeTrace_compl_isPreconnected (e : Sym2 V) :
    IsPreconnected (d.edgeTrace e)ᶜ := by
  obtain ⟨a, b⟩ := e
  by_cases h : G.Adj a b
  · rw [d.edgeTrace_mk h]
    exact ((d.complexArc h).isConnected_compl_range_of_injective
      (d.complexArc_injective h)).isPreconnected
  · have he : d.edgeTrace s(a,b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨u, v, huv, he, _⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h huv
      · exact h huv.symm
    simpa only [he, compl_empty] using (isPreconnected_univ : IsPreconnected (univ : Set ℂ))

theorem trace_compl_isPreconnected_of_ncard_le_two (S : Set (Sym2 V))
    (hS : S.ncard ≤ 2) : IsPreconnected (d.trace S)ᶜ := by
  have hn : IsPreconnected (⋃ e ∈ S, d.edgeTrace e)ᶜ := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simpa only [biUnion_empty, compl_empty] using
        (isPreconnected_univ : IsPreconnected (univ : Set ℂ))
    · have h1 : (S \ {e}).ncard ≤ 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem he]
        omega
      have he' : insert e (S \ {e}) = S := insert_sdiff_singleton.trans (insert_eq_of_mem he)
      rw [← he', biUnion_insert]
      rcases (Set.ncard_le_one_iff_eq (toFinite (S \ {e}))).mp h1 with hh | ⟨f, hh⟩
      · simpa only [hh, biUnion_empty, union_empty] using d.edgeTrace_compl_isPreconnected e
      · have hef : e ≠ f := by
          intro h
          subst f
          have hh' : e ∈ S \ {e} := hh.symm ▸ mem_singleton e
          exact hh'.2 (mem_singleton e)
        rw [hh, biUnion_singleton]
        exact isPreconnected_compl_union (d.edgeTrace_isCompact e) (d.edgeTrace_isCompact f)
          (d.edgeTrace_inter_subsingleton hef).isPreconnected (d.edgeTrace_compl_isPreconnected e)
          (d.edgeTrace_compl_isPreconnected f)
  rw [trace, union_comm]
  exact isPreconnected_compl_union_finite
    ((toFinite S).isCompact_biUnion fun e _ => d.edgeTrace_isCompact e) hn (finite_range _)

theorem every_face_has_three_edges (hm : 3 ≤ G.edgeSet.ncard)
    (f : TraceFace (d.trace G.edgeSet)) :
    3 ≤ {e : G.edgeSet | TraceIncident (d.openEdgeTrace e.val) f}.ncard := by
  let E := {e : Sym2 V | e ∈ G.edgeSet ∧ TraceIncident (d.openEdgeTrace e) f}
  have hEf : E.ncard = {e : G.edgeSet | TraceIncident (d.openEdgeTrace e.val) f}.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun e => ⟨⟨e.val, e.property.1⟩, e.property.2⟩
        invFun := fun e => ⟨e.val.val, e.val.property, e.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
  let F := connectedComponentIn (d.trace G.edgeSet)ᶜ x.val
  have hF : IsOpen F := (d.trace_isCompact (toFinite G.edgeSet)).isClosed.isOpen_compl.connectedComponentIn
  have hx : x.val ∈ F := mem_connectedComponentIn x.property
  have hfront : frontier F ⊆ d.trace E := by
    intro z hz
    have hzG : z ∈ d.trace G.edgeSet := by
      simpa only [compl_compl] using TauCeti.frontier_connectedComponentIn_subset_compl
        (d.trace_isCompact (toFinite G.edgeSet)).isClosed.isOpen_compl x.val hz
    rcases d.mem_trace.mp hzG with hv | ⟨e, he, hz⟩
    · exact d.mem_trace.mpr (.inl hv)
    · by_cases hV : z ∈ range d.complexPos
      · exact d.mem_trace.mpr (.inl hV)
      · refine d.mem_trace.mpr (.inr ⟨e, ⟨he, z, ⟨hz, hV⟩, ?_⟩, hz⟩)
        rw [ConnectedComponents.carrierIn_mk]
        exact frontier_subset_closure ‹z ∈ frontier F›
  rw [← hEf]
  by_contra! htwo
  have hc := d.trace_compl_isPreconnected_of_ncard_le_two E (by omega)
  have hFG : F ⊆ (d.trace G.edgeSet)ᶜ := connectedComponentIn_subset _ _
  have hFE : F ⊆ (d.trace E)ᶜ := hFG.trans (compl_subset_compl.mpr (d.trace_mono (fun _ h => h.1)))
  have hsub : (d.trace E)ᶜ ⊆ F := by
    apply hc.subset_of_closure_inter_subset hF ⟨x.val, hFE hx, hx⟩
    rintro z ⟨hz, hzE⟩
    by_contra h
    apply hzE (hfront ⟨hz, fun hi => h (interior_subset hi)⟩)
  have hGE : G.edgeSet ⊆ E := by
    intro e he
    obtain ⟨a, b⟩ := e
    have hab : G.Adj a b := he
    by_contra hn
    obtain ⟨z, hz⟩ := d.openEdgeTrace_nonempty hab
    have hzE : z ∈ (d.trace E)ᶜ := by
      intro h
      rcases d.mem_trace.mp h with hV | ⟨f, hf, hfz⟩
      · exact hz.2 hV
      · have hef : s(a,b) ≠ f := by rintro rfl; exact hn hf
        exact hz.2 (d.edgeTrace_inter_subset_vertices hef ⟨hz.1, hfz⟩)
    exact hFG (hsub hzE) (d.mem_trace.mpr (.inr ⟨s(a,b), he, hz.1⟩))
  have hle := Set.ncard_le_ncard hGE (toFinite E)
  omega

theorem incident_le_two (e : G.edgeSet) :
    Finite {f : TraceFace (d.trace G.edgeSet) // TraceIncident (d.openEdgeTrace e.val) f} ∧
      Nat.card {f : TraceFace (d.trace G.edgeSet) // TraceIncident (d.openEdgeTrace e.val) f} ≤ 2 := by
  rcases e with ⟨⟨a, b⟩, he⟩
  have h : G.Adj a b := he
  by_cases hb : G.IsBridge s(a,b)
  · let F := {f : TraceFace (d.trace G.edgeSet) // TraceIncident (d.openEdgeTrace s(a,b)) f}
    have : Subsingleton F := ⟨fun f g => Subtype.ext (d.bridgeIncident_le_one h hb f.property g.property)⟩
    exact ⟨inferInstance, (Finite.card_le_one_iff_subsingleton.mpr this).trans (by decide)⟩
  · obtain ⟨J, hJ, hUnion, hInter, hE⟩ := d.jordanCurve_of_not_isBridge le_rfl h hb
    rw [← hUnion]
    exact traceIncident_le_two hJ (d.trace_isCompact (toFinite _)) hInter
      (d.openEdgeTrace_isPreconnected h)
      (Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove G.edgeSet s(a,b)))

/-- A face incident to a nonbridge edge has the whole open edge in its frontier. -/
theorem openEdgeTrace_subset_frontier_of_incident {a b : V} (h : G.Adj a b)
    (hb : ¬G.IsBridge s(a,b)) {f : TraceFace (d.trace G.edgeSet)}
    (hf : TraceIncident (d.openEdgeTrace s(a,b)) f) :
    d.openEdgeTrace s(a,b) ⊆ frontier f.carrierIn := by
  obtain ⟨J, hJ, hUnion, hInter, hE⟩ := d.jordanCurve_of_not_isBridge le_rfl h hb
  revert f
  rw [← hUnion]
  intro f hf
  exact traceIncident_subset_frontier hJ (d.trace_isCompact (toFinite _)) hInter
    (d.openEdgeTrace_isPreconnected h) hE
    (Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove G.edgeSet s(a,b))) hf

theorem finite_faces_and_face_bound (hm : 3 ≤ G.edgeSet.ncard) :
    Finite (TraceFace (d.trace G.edgeSet)) ∧
      3 * Nat.card (TraceFace (d.trace G.edgeSet)) ≤ 2 * G.edgeSet.ncard := by
  classical
  let F := TraceFace (d.trace G.edgeSet)
  let P (e : G.edgeSet) (f : F) : Prop := TraceIncident (d.openEdgeTrace e.val) f
  have (e : G.edgeSet) : Finite {f : F // P e f} := (d.incident_le_two e).1
  have h3 (f : F) : 3 ≤ Nat.card {e : G.edgeSet // P e f} := by
    change 3 ≤ Nat.card ↥{e : G.edgeSet | P e f}
    rw [Nat.card_coe_set_eq]
    exact d.every_face_has_three_edges hm f
  let m : (Σ e : G.edgeSet, {f : F // P e f}) → F := fun ef => ef.2.val
  have hs : Surjective m := by
    intro f
    have hp : 0 < Nat.card {e : G.edgeSet // P e f} := lt_of_lt_of_le (by decide) (h3 f)
    obtain ⟨e⟩ := Finite.card_pos_iff.mp hp
    exact ⟨⟨e.val, f, e.property⟩, rfl⟩
  have : Finite F := Finite.of_surjective m hs
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite G.edgeSet
  refine ⟨inferInstance, ?_⟩
  let swap : (Σ e : G.edgeSet, {f : F // P e f}) ≃ (Σ f : F, {e : G.edgeSet // P e f}) :=
    ⟨fun ⟨e, f, h⟩ => ⟨f, e, h⟩, fun ⟨f, e, h⟩ => ⟨e, f, h⟩, fun _ => rfl, fun _ => rfl⟩
  calc
    3 * Nat.card F = ∑ _ : F, 3 := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    _ ≤ ∑ f : F, Nat.card {e : G.edgeSet // P e f} := Finset.sum_le_sum fun f _ => h3 f
    _ = ∑ e : G.edgeSet, Nat.card {f : F // P e f} := by
      rw [← Nat.card_sigma, ← Nat.card_sigma]
      exact Nat.card_congr swap.symm
    _ ≤ ∑ _ : G.edgeSet, 2 := Finset.sum_le_sum fun e _ => (d.incident_le_two e).2
    _ = 2 * G.edgeSet.ncard := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.mul_comm]
      rfl

/-- A drawing of a finite graph has finitely many complementary components. -/
theorem finite_traceFaces : Finite (TraceFace (d.trace G.edgeSet)) := by
  by_cases hm : 3 ≤ G.edgeSet.ncard
  · exact (d.finite_faces_and_face_bound hm).1
  · have h := d.trace_compl_isPreconnected_of_ncard_le_two G.edgeSet (by omega)
    have : Subsingleton (TraceFace (d.trace G.edgeSet)) := ⟨fun x y => by
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe y
      exact (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr
        (h.subset_connectedComponentIn a.property subset_rfl b.property)).symm⟩
    infer_instance

/-- The complement of a drawing has at least one more face than the cycle rank of
any spanning forest, with an allowance for the number of graph components. -/
theorem edge_vertex_face_bound [Nonempty V] (H : SimpleGraph V) (hHG : H ≤ G)
    (hfin : Finite (TraceFace (d.trace H.edgeSet))) :
    H.edgeSet.ncard + 2 ≤ Nat.card V + Nat.card (TraceFace (d.trace H.edgeSet)) := by
  classical
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases hf : H.IsAcyclic
    · have hle := hf.ncard_edgeSet_add_one_le_card
      obtain ⟨x, hx⟩ := (d.trace_isCompact (toFinite H.edgeSet)).isBounded.nonempty_compl
      have hpos : 0 < Nat.card (TraceFace (d.trace H.edgeSet)) :=
        Finite.card_pos_iff.mpr ⟨ConnectedComponents.mk ⟨x, hx⟩⟩
      omega
    · obtain ⟨a, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hf
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | @cons a b a' h p =>
        have he : s(a,b) ∈ H.edgeSet := h
        have hnb : ¬H.IsBridge s(a,b) := by
          intro hb
          exact hb.notMem_edges_of_isCycle hp (by simp)
        let R := H.deleteEdges {s(a,b)}
        have hR : R.edgeSet = H.edgeSet \ {s(a,b)} := edgeSet_deleteEdges _
        have hle : R ≤ H := deleteEdges_le _
        have hlt : R < H := by
          apply lt_of_le_of_ne hle
          intro hEq
          have hn : s(a,b) ∉ R.edgeSet := by simp [hR]
          exact hn (hEq.symm ▸ he)
        obtain ⟨J, hJ, hUnion, _, hE⟩ := d.jordanCurve_of_not_isBridge hHG h hnb
        let T := d.trace R.edgeSet
        have hT : IsClosed T := (d.trace_isCompact (toFinite R.edgeSet)).isClosed
        have hU : J ∪ T = d.trace H.edgeSet := by simpa only [T, hR] using hUnion
        have hJT : (J \ T).Nonempty := by
          obtain ⟨z, hz⟩ := d.openEdgeTrace_nonempty (hHG h)
          exact ⟨z, hE hz, fun hTz =>
            Set.disjoint_left.mp (d.openEdgeTrace_disjoint_remove H.edgeSet s(a,b)) hz (hR ▸ hTz)⟩
        let m : TraceFace (J ∪ T) → TraceFace T := traceFaceMap subset_union_right
        have hms : Surjective m := traceFaceMap_surjective_of_jordan hJ hT
        have hmn : ¬Injective m := traceFaceMap_not_injective_of_jordan hJ hT hJT
        have : Finite (TraceFace (J ∪ T)) := hU.symm ▸ hfin
        have : Finite (TraceFace T) := Finite.of_surjective m hms
        let _ := Fintype.ofFinite (TraceFace (J ∪ T))
        let _ := Fintype.ofFinite (TraceFace T)
        have hcount : Nat.card (TraceFace T) < Nat.card (TraceFace (J ∪ T)) := by
          simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective m hms hmn
        have hEdges : R.edgeSet.ncard = H.edgeSet.ncard - 1 := by
          rw [hR, Set.ncard_sdiff_singleton_of_mem he]
        have hPos : 0 < H.edgeSet.ncard := (Set.ncard_pos (toFinite _)).mpr ⟨s(a,b), he⟩
        have hInd := ih R hlt (hle.trans hHG) (inferInstance : Finite (TraceFace T))
        rw [hU] at hcount
        change R.edgeSet.ncard + 2 ≤ Nat.card V + Nat.card (TraceFace T) at hInd
        omega

end SimpleGraph.PlaneDrawing
