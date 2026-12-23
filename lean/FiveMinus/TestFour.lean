module

public import FiveMinus.TestFourAttach
public import FiveMinus.TestRepeat

@[expose] public section

/-! The four-cycle reduction tests are supported by deleting names and contracting the
paths through their original cycle vertex. -/

noncomputable section
namespace FiveMinus.FourCycle

open Finset SimpleGraph

universe u
variable {V : Type*} [DecidableEq V] {k : ℕ} {G : SimpleGraph V} {s : Finset V}
  {rim : Fin k → V} {L : StarEvaluation V}
variable (C : FourCycle G s) (g : Supported.{u} G rim s)
  (hv : ∀ i j, rim i ≠ C.vertex j)

private theorem stage_subset (R : Finset (Fin 4)) : (C.stage R).live ⊆ s :=
  fun _ hx => (C.mem_stage R _ |>.mp hx).1

include g hv in
private theorem stage_rim (R : Finset (Fin 4)) (i : Fin k) : rim i ∈ (C.stage R).live := by
  refine (C.mem_stage R _).mpr ⟨g.rim i, ?_⟩
  intro hm
  obtain ⟨j,_,hj⟩ := mem_map.mp hm
  exact hv i j hj.symm

private theorem stage_subset_erase (R : Finset (Fin 4)) (i : Fin 4) :
    (C.stage R).live ⊆ (C.stage (R.erase i)).live := by
  intro x hx
  obtain ⟨hs,hR⟩ := (C.mem_stage R x).mp hx
  exact (C.mem_stage _ x).mpr ⟨hs, fun h => hR (Finset.map_subset_map.mpr (erase_subset i R) h)⟩

include g hv in
private theorem hosted_merge {i a : Fin 4} {R : Finset (Fin 4)} {b : V}
    (hi : i ∈ R) (ha : a ∉ R) (hia : G.Adj (C.vertex i) (C.vertex a))
    (hb : b ∈ C.initial.neighbors (C.vertex i)) (hbmem : b ∈ (C.stage R).live)
    (hab : C.vertex a ≠ b) :
    ((C.stage R).identify (C.vertex a) b).Hosted.{u} rim := by
  let S := (C.stage (R.erase i)).live
  let T := (C.stage R).live.erase (C.vertex a)
  have ib : G.Adj (C.vertex i) b := ((NamedTest.mem_neighbors _ _ _).mp hb).2
  have alive : C.vertex a ∈ (C.stage R).live := (C.vertex_mem_stage R a).mpr ha
  have ilive : C.vertex i ∈ S := (C.vertex_mem_stage _ i).mpr (notMem_erase _ _)
  have gone : C.vertex i ∉ (C.stage R).live := fun h => (C.vertex_mem_stage R i).mp h hi
  have sub : T ⊆ S := fun _ hx => C.stage_subset_erase R i (mem_erase.mp hx).2
  have rm (j : Fin k) : rim j ∈ T := mem_erase.mpr ⟨hv j a, C.stage_rim g hv R j⟩
  have bT : b ∈ T := mem_erase.mpr ⟨hab.symm,hbmem⟩
  let π (x : V) := if x = C.vertex i then b else NamedTest.replace (C.vertex a) b x
  have hneq (x : V) (hx : x ∈ (C.stage R).live) : x ≠ C.vertex i := fun he => gone (he ▸ hx)
  have agrees (x : V) (hx : x ∈ (C.stage R).live) : π x = NamedTest.replace (C.vertex a) b x :=
    ite_eq_right (hneq x hx)
  have piI : π (C.vertex i) = b := ite_eq_left rfl
  have piA : π (C.vertex a) = b := (agrees _ alive).trans (ite_eq_left rfl)
  have fix (x : V) (hx : x ∈ T) : π x = x :=
    (agrees x (mem_erase.mp hx).2).trans (ite_eq_right (mem_erase.mp hx).1)
  have apart (x : V) (hx : x ∈ S) (xi : x ≠ C.vertex i) : x ∈ (C.stage R).live := by
    obtain ⟨xs,xnot⟩ := (C.mem_stage _ x).mp hx
    refine (C.mem_stage _ _).mpr ⟨xs, ?_⟩
    intro h
    obtain ⟨j,jR,hj⟩ := mem_map.mp h
    have ji : j ≠ i := fun hj' => xi (hj.symm.trans (congrArg C.vertex hj'))
    exact xnot (mem_map.mpr ⟨j,mem_erase.mpr ⟨ji,jR⟩,hj⟩)
  have maps (x : V) (hx : x ∈ S) : π x ∈ T := by
    by_cases xi : x = C.vertex i
    · simpa only [xi,piI] using bT
    have live := apart x hx xi
    by_cases xa : x = C.vertex a
    · simpa only [xa,piA] using bT
    exact (fix x (mem_erase.mpr ⟨xa,live⟩)).symm ▸ mem_erase.mpr ⟨xa,live⟩
  have source := g.restrict (C.stage_subset (R.erase i)) (C.stage_rim g hv (R.erase i))
    (J := G) (fun _ _ _ _ h => h)
  have host := source.image sub rm π maps fix (by
    intro f hf x
    let z : ↥S := ⟨b,sub bT⟩
    have iz : f ⟨C.vertex i,ilive⟩ = f z :=
      hf _ _ ib (piI.trans (fix b bT).symm)
    by_cases xi : x.val = C.vertex i
    · have src : x = ⟨C.vertex i,ilive⟩ := Subtype.ext xi
      have dst : (⟨π x.val,sub (maps _ x.property)⟩ : ↥S) = z :=
        Subtype.ext ((congrArg π xi).trans piI)
      rw [dst,src]
      exact iz
    by_cases xa : x.val = C.vertex a
    · have dst : (⟨π x.val,sub (maps _ x.property)⟩ : ↥S) = z :=
        Subtype.ext ((congrArg π xa).trans piA)
      rw [dst]
      exact (hf ⟨C.vertex i,ilive⟩ x (xa.symm ▸ hia) (piI.trans ((congrArg π xa).trans piA).symm)).symm.trans iz
    exact congrArg f (Subtype.ext (fix _ (mem_erase.mpr ⟨xa,apart _ x.property xi⟩)).symm))
  refine ⟨_,host,?_⟩
  intro x _ y _ xy h
  rcases h with ⟨p,hp,q,hq,hpx,hqy,e⟩ | ⟨p,hp,q,hq,hpx,hqy,e⟩
  · exact ⟨xy,⟨p,C.stage_subset_erase R i hp⟩,⟨q,C.stage_subset_erase R i hq⟩,e,
      (agrees _ hp).trans hpx,(agrees _ hq).trans hqy⟩
  · exact False.elim e

private theorem both_of_hosted {t : NamedTest V} {j : Fin 4}
    (h : t.Hosted.{u} rim) (live : C.vertex j ∈ t.live) (loop : ¬ t.apart (C.vertex j) (C.vertex j))
    (sub : t.live ⊆ s) (hv : ∀ i j, rim i ≠ C.vertex j)
    (admit : ∀ t : NamedTest V, t.Hosted.{u} rim → t.live ⊂ s → L.admissible t) :
    L.CanRepeat t (C.vertex j) ∧ L.admissible (t.drop (C.vertex j)) :=
  ⟨h.canRepeat (fun i => hv i j) live loop sub admit,
    admit _ (h.drop (fun i => hv i j))
      (Finset.ssubset_of_ssubset_of_subset (erase_ssubset live) sub)⟩

include g hv in
/-- Proper supported tests provide the admissibility required by the four-cycle reduction. -/
theorem reductionPlan_of_supported
    (admit : ∀ t : NamedTest V, t.Hosted.{u} rim → t.live ⊂ s → L.admissible t) :
    C.ReductionPlan L where
  initial i := (NamedTest.hosted_graph g).canRepeat (fun j => hv j i) (C.live i) G.irrefl
    (Subset.rfl) admit
  merged {i} {a} {R} {b} hi ha hia hb hbmem hab {j} hj hja hjb := by
    have h := C.hosted_merge g hv hi ha hia hb hbmem hab
    have live := mem_erase.mpr ⟨fun he => hja (C.vertex.injective he),
      (C.vertex_mem_stage _ _).mpr hj⟩
    have uniq {x : V} (he : NamedTest.replace (C.vertex a) b x = C.vertex j) : x = C.vertex j := by
      unfold NamedTest.replace at he
      split at he
      · exact (hjb he.symm).elim
      · exact he
    exact C.both_of_hosted h live (by
      rintro ⟨p,_,q,_,hp,hq,e⟩
      rw [uniq hp, uniq hq] at e
      exact G.irrefl e)
      (fun _ hx => C.stage_subset _ (mem_erase.mp hx).2) hv admit

end FiveMinus.FourCycle
