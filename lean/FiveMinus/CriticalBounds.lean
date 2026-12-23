module

public import FiveMinus.CriticalDisc
public import FiveMinus.ChargesFaceEdges
public import FiveMinus.PlaneMapSubdiscBound

@[expose] public section

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.Disc
open SimpleGraph Finset
open scoped Classical
universe u
variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

theorem Critical.deleted (h : P.Critical) (v : M.Vertex) :
    (M.underlyingGraph.induce {x | x ≠ v}).Preconnected := by
  obtain ⟨_,k,m,B,W,inst,o,ho,Q,hm,fit,⟨w⟩⟩ := h
  obtain ⟨col⟩ := five_colour contractionClosed eulerBound _ (B.planar o ho Q)
  have t : ∀ a, ((components B.graph.edgeFinset).induce {x | x ≠ a}).Preconnected :=
    (w.twoConnected_of_colouring (B.decomp o ho Q hm fit) col B.front.length w.rim).2
  rw [components,coe_edgeFinset,fromEdgeSet_edgeSet] at t
  let e : B.graph ≃g M.underlyingGraph := ⟨B.num,Iff.rfl⟩
  have hb : Set.BijOn e {x | x ≠ e.symm v} {x | x ≠ v} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro x hx
      exact fun he => hx (e.injective (he.trans (e.apply_symm_apply v).symm))
    · intro y hy
      exact ⟨e.symm y, fun he => hy (e.symm.injective he), e.apply_symm_apply y⟩
  exact (e.induce hb).preconnected_iff.mp (t (e.symm v))

theorem Critical.simple (h : P.Critical) : ∀ f, M.SimpleFace f :=
  M.simpleFace_of_vertex_deletion P.sphere h.1 h.deleted

theorem Critical.len (h : P.Critical) : ∀ f, 3 ≤ M.perimeter f :=
  M.perimeter_ge_three h.1 (M.rot_ne_of_vertex_deletion h.1
    (by have : 3 ≤ P.rimLength := P.length; have := P.order_add_rimLength; omega) h.deleted)

theorem induction_of_minimum (hs : M.SimpleEdges)
    (min : 0 < P.order → ∀ x ∉ P.rim, 5 ≤ M.underlyingGraph.degree x)
    (large : P.Larger) : (Split.Filling.ofDisc P).Induction := by
  constructor
  · change P.order = 0 → 0 ≤ P.deficiency
    have := P.rimLength_le_edges
    unfold deficiency
    omega
  · change P.order = 1 → 2 ≤ P.deficiency
    intro one
    let x := P.interior ⟨0,by omega⟩
    have off := (mem_sdiff.mp x.property).2
    have deg := min (by omega) x.val off
    rw [← card_neighborSet_eq_degree] at deg
    have le : Fintype.card (M.underlyingGraph.neighborSet x.val) ≤
        Fintype.card {d : D // M.tail d = x.val} := by
      have ex (a : M.underlyingGraph.neighborSet x.val) :
          ∃ d : {d : D // M.tail d = x.val}, M.head d.val = a.val := by
        obtain ⟨_,d,hd,he⟩ := (show M.underlyingGraph.Adj x.val a.val from a.property)
        exact ⟨⟨d,hd⟩,he⟩
      choose f hf using ex
      exact Fintype.card_le_of_injective f fun a b eq =>
        Subtype.ext ((hf a).symm.trans ((congrArg (fun d => M.head d.val) eq).trans (hf b)))
    rw [P.singleton_deficiency hs off one]
    omega
  · intro m
    have b := (Rat.cast_le (K := ℝ)).mpr (large m)
    unfold Area.discountedDefect Area.defect Area.rho at b
    unfold Split.rho Split.Filling.score Split.Filling.ofDisc deficiency
    push_cast at b ⊢
    unfold longInnerFaces at b
    norm_num at b ⊢
    linarith
end FiveMinus.PlaneMap.RotationSystem.Disc
