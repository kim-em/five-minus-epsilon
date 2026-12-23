module

public import FiveMinus.Supported
public import FiveMinus.Euler
public import FiveMinus.FrameGlue
public import FiveMinus.StarWitness

@[expose] public section

/-! Bound a test even when some forbidden constraints are loops. -/
noncomputable section
namespace FiveMinus
open SimpleGraph Finset
open scoped Classical
universe u
variable {k m l n : ℕ} {V : Type} [Fintype V] {W : Type u} [Fintype W]
    {H : SimpleGraph (Fin k)}

def Filling.net (a : Filling (Fin k) V) := components (a.eqs ∪ a.neqs)

theorem Filling.fits_net (a : Filling (Fin k) V) (hp : a.net.IsPlanar) (eu : EulerBound.{0})
    (lo : 3 ≤ Fintype.card V) (hi : 4 * Fintype.card V ≤ 3 * l) : a.Fits l := by
  let loops := univ.image (fun x : V => s(x,x))
  have sub : a.neqs ⊆ a.net.edgeFinset ∪ loops := by
    intro e
    induction e using Sym2.ind with
    | mk x y =>
      intro h
      by_cases e : x = y
      · subst y
        exact mem_union_right _ (mem_image_of_mem (fun z : V => s(z,z)) (mem_univ x))
      · exact mem_union_left _ (mem_edgeFinset.mpr ⟨mem_union_right _ h,e⟩)
  have he := (card_le_card sub).trans (card_union_le _ _)
  have hl : loops.card ≤ Fintype.card V := card_image_le.trans_eq card_univ
  have hn := eu _ hp lo
  constructor
  · rw [Nat.card_eq_fintype_card]; omega
  · omega

set_option maxHeartbeats 1000000 in
theorem NamedTest.net_unindexed (t : NamedTest (Fin k ⊕ Fin m)) :
    let : DecidableEq t.Interior := fun a b => Classical.propDecidable (a = b)
    components (t.unindexed.eqs ∪ t.unindexed.neqs) ≤ (t.filling Sum.inl).net.comap t.rimSumEquiv := by
  intro _ x y h
  let : DecidableEq (t.Alive Sum.inl) := fun a b => Classical.propDecidable (a = b)
  let : DecidableEq t.Interior := fun a b => Classical.propDecidable (a = b)
  have lift (s : Finset (Sym2 (t.Alive Sum.inl))) (a : s(x,y) ∈ pairs t.rimSumEquiv.symm s) :
      s(t.rimSumEquiv x,t.rimSumEquiv y) ∈ s := by
    obtain ⟨e,he,eq⟩ := (mem_pairs _ _ _).mp a
    have heq : e = s(t.rimSumEquiv x,t.rimSumEquiv y) :=
      (Sym2.map.injective t.rimSumEquiv.symm.injective) (by simpa using eq)
    exact heq ▸ he
  refine ⟨?_, t.rimSumEquiv.injective.ne h.ne⟩
  rcases mem_union.mp (show s(x,y) ∈ t.unindexed.eqs ∪ t.unindexed.neqs from h.1) with a|a
  · exact mem_union_left _ (lift _ a)
  · exact mem_union_right _ (lift _ a)

set_option maxHeartbeats 1000000 in
theorem NamedTest.admits_drawn (o : Outside H W) (B : Book.Frame.{u} o.G o.b)
    (inj : Function.Injective o.b) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (hk : 3 ≤ k) (bound : 4 * (k + m) ≤ 3 * l)
    (t : NamedTest (Fin k ⊕ Fin m)) (size : Fintype.card W + Fintype.card t.Interior < n)
    (h : Drawn.{u} (t.filling Sum.inl).net (t.filling Sum.inl).rim) :
    t.AdmitsReplacement o l n := by
  apply t.admitsReplacement_unindexed o size
  · let : DecidableEq t.Interior := fun a b => Classical.propDecidable (a = b)
    let A : Drawn.{u} (components (t.unindexed.eqs ∪ t.unindexed.neqs)) Sum.inl :=
      h.restrict t.rimSumEquiv.toEmbedding (fun _ => rfl) t.net_unindexed
    exact (Book.Frame.planarJoin o B A.frame.some inj closed).mono (o.join_le t.unindexed)
  · exact CrossFree.filling _ h.nc le_rfl
  · apply Filling.fits_net _ (h.planar closed) eu
    · rw [← Fintype.card_congr t.rimSumEquiv,Fintype.card_sum,Fintype.card_fin]
      omega
    · have hsub := Fintype.card_le_of_injective (Subtype.val : t.Alive Sum.inl → Fin k ⊕ Fin m)
        Subtype.val_injective
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hsub
      exact (Nat.mul_le_mul_left 4 hsub).trans bound
end FiveMinus
