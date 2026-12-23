module

public import FiveMinus.EulerProofCounting

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! The Euler identity for connected plane drawings. -/

noncomputable section
open Set Function SimpleGraph

namespace FiveMinus

private theorem one_more_of_two_preimages {A B : Type*} [Finite B]
    (p : A → B) (hp : Surjective p) (a b : A) (hab : a ≠ b) (hpa : p a = p b)
    (h : Set.InjOn p ({a}ᶜ : Set A)) : Finite A ∧ Nat.card A = Nat.card B + 1 := by
  classical
  let q : A → Option B := fun c => if c = a then none else some (p c)
  have hq : Bijective q := by
    constructor
    · intro x y hxy
      by_cases hx : x = a <;> by_cases hy : y = a
      · exact hx.trans hy.symm
      · simp [q, hx, hy] at hxy
      · simp [q, hx, hy] at hxy
      · exact h hx hy (by simpa [q, hx, hy] using hxy)
    · rintro (_ | c)
      · exact ⟨a, by simp [q]⟩
      · obtain ⟨x, hx⟩ := hp c
        by_cases hxa : x = a
        · have hpb : p b = c := hpa.symm.trans (hxa ▸ hx)
          exact ⟨b, by simp [q, hab.symm, hpb]⟩
        · exact ⟨x, by simp [q, hxa, hx]⟩
  exact ⟨Finite.of_injective q hq.1,
    (Nat.card_congr (Equiv.ofBijective q hq)).trans Finite.card_option⟩

/-- A Jordan curve whose exposed part is an open edge adds exactly one face. -/
theorem traceFace_card_union_jordan {J T : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hT : IsCompact T) (hJT : IsPreconnected (J ∩ T))
    (hE : IsConnected (J \ T)) [Finite (TraceFace T)] :
    Finite (TraceFace (J ∪ T)) ∧ Nat.card (TraceFace (J ∪ T)) = Nat.card (TraceFace T) + 1 := by
  let p : TraceFace (J ∪ T) → TraceFace T := traceFaceMap subset_union_right
  let q : TraceFace (J ∪ T) → TraceFace J := traceFaceMap subset_union_left
  obtain ⟨z, hzJ, hzT⟩ := hE.nonempty
  let F : TraceFace T := ConnectedComponents.mk ⟨z, hzT⟩
  have hEF : J \ T ⊆ F.carrierIn := by
    rw [ConnectedComponents.carrierIn_mk]
    exact hE.isPreconnected.subset_connectedComponentIn ⟨hzJ, hzT⟩ (fun _ hx => hx.2)
  have huniq {a b : TraceFace (J ∪ T)} (hab : a ≠ b) (hp : p a = p b) : p a = F := by
    by_contra hn
    have hsub : (p a).carrierIn ⊆ Jᶜ := by
      intro y hy hyJ
      exact hn (ConnectedComponents.eq_of_mem_carrierIn hy
        (hEF ⟨hyJ, ConnectedComponents.carrierIn_subset _ hy⟩))
    apply hab
    apply traceFace_union_injective hJ.isCompact hT hJT _ hp
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have hx : x.val ∈ (p (ConnectedComponents.mk x)).carrierIn :=
      ConnectedComponents.mem_carrierIn_iff.mpr ⟨fun hx => x.2 (.inr hx), rfl⟩
    have hy : y.val ∈ (p (ConnectedComponents.mk x)).carrierIn := by
      rw [hp]
      exact ConnectedComponents.mem_carrierIn_iff.mpr ⟨fun hy => y.2 (.inr hy), rfl⟩
    exact traceFaceMap_eq_of_same_component subset_union_left x.2 y.2
      ((ConnectedComponents.isPreconnected_carrierIn _).subset_connectedComponentIn hx hsub hy)
  have hps : Surjective p := traceFaceMap_surjective_of_jordan hJ hT.isClosed
  have hpn : ¬Injective p := traceFaceMap_not_injective_of_jordan hJ hT.isClosed hE.nonempty
  obtain ⟨a, b, hpa, hab⟩ := not_injective_iff.mp hpn
  have hpaF : p a = F := huniq hab hpa
  obtain ⟨c, _, hc⟩ := (Nat.card_eq_two_iff' (q a)).mp hJ.natCard_connectedComponents_compl_eq_two
  refine one_more_of_two_preimages p hps a b hab hpa ?_
  intro x hx y hy hxy
  by_contra hne
  have hxp := (huniq hne hxy).trans hpaF.symm
  have hyp := hxy.symm.trans hxp
  have hxa : q x ≠ q a := fun hq => hx (traceFace_union_injective hJ.isCompact hT hJT hq hxp)
  have hya : q y ≠ q a := fun hq => hy (traceFace_union_injective hJ.isCompact hT hJT hq hyp)
  exact hne (traceFace_union_injective hJ.isCompact hT hJT ((hc (q x) hxa).trans (hc (q y) hya).symm) hxy)

end FiveMinus

namespace SimpleGraph.PlaneDrawing
open FiveMinus

variable {V : Type*} [Finite V] {G : SimpleGraph V} (d : PlaneDrawing G)

private theorem face_subsingleton_of_acyclic (H : SimpleGraph V) (hHG : H ≤ G) (hh : H.IsAcyclic) :
    Subsingleton (TraceFace (d.trace H.edgeSet)) := by
  classical
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    rcases H.edgeSet.eq_empty_or_nonempty with h | ⟨⟨a, b⟩, he⟩
    · have hT : d.trace H.edgeSet = range d.complexPos := by simp [trace, h]
      rw [hT]
      have hrank : 1 < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        exact Cardinal.one_lt_two
      have hc := ((finite_range d.complexPos).countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected
      refine ⟨fun f g => ?_⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe g
      exact (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr
        (hc.subset_connectedComponentIn x.property Subset.rfl y.property)).symm
    · let R := H.deleteEdges {s(a,b)}
      have hR : R.edgeSet = H.edgeSet \ {s(a,b)} := edgeSet_deleteEdges _
      have hle : R ≤ H := deleteEdges_le _
      have hlt : R < H := by
        apply lt_of_le_of_ne hle
        intro hEq
        have hn : s(a,b) ∉ R.edgeSet := by simp [hR]
        exact hn (hEq.symm ▸ he)
      have hc := ih R hlt (hle.trans hHG) (hh.anti hle)
      have hBridge : H.IsBridge s(a,b) := (isBridge_iff_forall_cycle_notMem he).mpr
        (fun v p hp _ => hh p hp)
      let m := traceFaceMap (d.trace_mono (sdiff_subset : H.edgeSet \ {s(a,b)} ⊆ H.edgeSet))
      have hInj : Injective m := d.bridgeFaceMap_injective hHG (show H.Adj a b from he) hBridge
      have hSub : Subsingleton (TraceFace (d.trace (H.edgeSet \ {s(a,b)}))) := hR ▸ hc
      exact ⟨fun f g => hInj (hSub.elim (m f) (m g))⟩

/-- Euler's formula for a connected finite graph drawn by simple arcs in the plane. -/
theorem euler_face_identity (H : SimpleGraph V) (hHG : H ≤ G) (hc : H.Connected) :
    Finite (TraceFace (d.trace H.edgeSet)) ∧
      Nat.card V + Nat.card (TraceFace (d.trace H.edgeSet)) = H.edgeSet.ncard + 2 := by
  classical
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases ha : H.IsAcyclic
    · have : Subsingleton (TraceFace (d.trace H.edgeSet)) := d.face_subsingleton_of_acyclic H hHG ha
      obtain ⟨x, hx⟩ := (d.trace_isCompact (toFinite H.edgeSet)).isBounded.nonempty_compl
      let F : TraceFace (d.trace H.edgeSet) := ConnectedComponents.mk ⟨x, hx⟩
      let _ : Unique (TraceFace (d.trace H.edgeSet)) := ⟨⟨F⟩, fun _ => Subsingleton.elim _ _⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_unique (α := TraceFace (d.trace H.edgeSet)),
        ← (show H.IsTree from ⟨hc, ha⟩).ncard_edgeSet_add_one]
    · obtain ⟨a, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp ha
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
        have hRc : R.Connected := hc.preconnected.connected_deleteEdges_of_not_isBridge hnb
        obtain ⟨hfin, hind⟩ := ih R hlt (hle.trans hHG) hRc
        obtain ⟨J, hJ, hUnion, hInter, _⟩ := d.jordanCurve_of_not_isBridge hHG h hnb
        let T := d.trace R.edgeSet
        have hU : J ∪ T = d.trace H.edgeSet := by simpa only [T, hR] using hUnion
        have hE : J \ T = d.openEdgeTrace s(a,b) := by
          rw [← d.trace_sdiff_remove he, ← hU, ← hR]
          change J \ T = (J ∪ T) \ T
          ext z
          simp only [mem_sdiff, mem_union]
          tauto
        have hCon : IsConnected (J \ T) := by
          rw [hE]
          exact ⟨d.openEdgeTrace_nonempty (hHG h), d.openEdgeTrace_isPreconnected (hHG h)⟩
        have hTi : IsPreconnected (J ∩ T) := by simpa only [T, hR] using hInter
        have : Finite (TraceFace T) := hfin
        obtain ⟨hfin', hcount⟩ := traceFace_card_union_jordan hJ
          (d.trace_isCompact (toFinite R.edgeSet)) hTi hCon
        have hEdges : R.edgeSet.ncard = H.edgeSet.ncard - 1 := by
          rw [hR, Set.ncard_sdiff_singleton_of_mem he]
        have hPos : 0 < H.edgeSet.ncard := (Set.ncard_pos (toFinite _)).mpr ⟨s(a,b), he⟩
        change Finite (TraceFace (J ∪ T)) at hfin'
        change Nat.card (TraceFace (J ∪ T)) = Nat.card (TraceFace T) + 1 at hcount
        rw [hU] at hfin' hcount
        refine ⟨hfin', ?_⟩
        change Nat.card V + Nat.card (TraceFace T) = R.edgeSet.ncard + 2 at hind
        omega

end SimpleGraph.PlaneDrawing
