module

public import FiveMinus.TestRepeat
public import FiveMinus.ChargesMinor

@[expose] public section

/-! Preserving a witness through the identification of two nonadjacent
neighbours of an interior five. -/
noncomputable section
namespace FiveMinus.Discharge.SupportedGraph
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type*} {k : ℕ} {r : Fin k → V}
    {L : StarEvaluation V} {P R H : SupportedGraph V} {a b v : V}

theorem merge_keeps_rim (h : R.Below P) (ha : a ∉ R.live) (hv : v ∉ R.live) (b : V) :
    R.Below (P.merge v a b) := by
  have mem {x : V} (hx : x ∈ R.live) : x ∈ (P.merge v a b).live :=
    mem_erase.mpr ⟨fun e => ha (e ▸ hx),mem_erase.mpr ⟨fun e => hv (e ▸ hx),h.1 hx⟩⟩
  refine ⟨fun _ hx => mem hx,?_⟩
  intro x y xy
  have hx := R.supported xy
  have hy := R.supported xy.symm
  exact ⟨xy.ne,mem hx,mem hy,x,(mem_erase.mp (mem hx)).2,y,(mem_erase.mp (mem hy)).2,
    ite_eq_right (show x ≠ a from fun e => ha (e ▸ hx)),
    ite_eq_right (show y ≠ a from fun e => ha (e ▸ hy)),h.2 xy⟩

theorem merge_supported (g : Supported.{u} P.graph r P.live)
    (hv : ∀ i, r i ≠ v) (ha : ∀ i, r i ≠ a)
    (ab : a ≠ b) (va : P.graph.Adj v a) (vb : P.graph.Adj v b) :
    Supported.{u} (P.merge v a b).graph r (P.merge v a b).live := by
  let H := P.merge v a b
  have hb : b ∈ H.live := mem_erase.mpr ⟨ab.symm,mem_erase.mpr ⟨vb.ne.symm,P.supported vb.symm⟩⟩
  have br := split_branches (G := P) (H := H) H.below_refl ab va vb hb
  have rim (i) : r i ∈ H.live :=
    mem_erase.mpr ⟨ha i,mem_erase.mpr ⟨hv i,g.rim i⟩⟩
  have fix (i) : P.identifiedName a v b (r i) = r i := merged_name_at_other (ha i) (hv i)
  let rr : Fin k → P.KeptNames H a v b :=
    fun i => ⟨r i,(fix i).symm ▸ rim i⟩
  have src (x : P.KeptNames H a v b) : x.val ∈ P.live := by
    by_cases e : x.val = v
    · exact e.symm ▸ P.supported va
    by_cases f : x.val = a
    · exact f.symm ▸ P.supported va.symm
    have eq := merged_name_at_other (G := P) (b := b) f e
    exact eq ▸ merge_live_subset (P := P) H.below_refl x.property
  let j : P.KeptNames H a v b ↪ ↥P.live :=
    ⟨fun x => ⟨x.val,src x⟩,fun _ _ e => by
      have he := congrArg (Subtype.val : ↥P.live → V) e
      exact Subtype.ext he⟩
  have draw : Drawn.{u} (P.graph.comap (P.sourceEmbed H a v b)) rr :=
    g.drawn.restrict j (fun _ => rfl) le_rfl
  exact ⟨rim,draw.contract br (fun i => Subtype.ext (fix i))⟩

structure PinResult [DecidableEq V] (L : StarEvaluation V) (r : Fin k → V)
    (R P : SupportedGraph V) (v a b : V) where
  H : SupportedGraph V
  below : H.Below (P.merge v a b)
  minimal : MinimalZero L R H
  drawing : Supported.{u} H.graph r H.live
  removed : ∃ y, H.graph.Adj b y ∧ P.graph.Adj a y ∧ ¬ P.graph.Adj b y
  kept : ∃ y, H.graph.Adj b y ∧ P.graph.Adj b y ∧ ¬ P.graph.Adj a y
  degree : ∀ x ∈ H.live, x ∉ L.rim → 5 ≤ (H.test.neighbors x).card

variable [Fintype V]

theorem MinimalZero.pinClassical (w : MinimalZero L R P) (g : Supported.{u} P.graph r P.live)
    (rim : R.live = L.rim) (rr : ∀ i, r i ∈ L.rim)
    (admit : ∀ t : NamedTest V, t.Hosted.{u} r → t.live ⊂ P.live → L.admissible t)
    (hv : v ∉ L.rim) (ha : a ∉ L.rim) (hb : b ∉ L.rim)
    (ab : a ≠ b) (va : P.graph.Adj v a) (vb : P.graph.Adj v b)
    (five : (P.test.neighbors v).card = 5) (nonadj : ¬ P.graph.Adj a b) :
    Nonempty (PinResult.{u} L r R P v a b) := by
  have off {x} (hx : x ∉ L.rim) (i) : r i ≠ x := fun e => hx (e ▸ rr i)
  have vl := P.supported va
  have al := P.supported va.symm
  have rep := (NamedTest.hosted_graph g).canRepeat (off hv) vl P.graph.irrefl
    Finset.Subset.rfl admit
  have zero := P.merge_zero L vl hv ha ab ((NamedTest.mem_neighbors _ _ _).mpr ⟨al,va⟩)
    ((NamedTest.mem_neighbors _ _ _).mpr ⟨P.supported vb.symm,vb⟩) five nonadj rep w.zero
  have incl := merge_keeps_rim w.rimBelow (show a ∉ R.live by rwa [rim])
    (show v ∉ R.live by rwa [rim]) b
  have draw := merge_supported g (off hv) (off ha) ab va vb
  have sub {Q} (hr : R.Below Q) (hq : Q.Below (P.merge v a b)) :
      Supported.{u} Q.graph r Q.live :=
    draw.restrict hq.1 (fun i => hr.1 (by rw [rim]; exact rr i)) (fun _ _ _ _ e => hq.2 e)
  have pos (Q) (hr : R.Below Q) (hq : Q.Below (P.merge v a b)) : 0 ≤ L.value Q.test :=
    L.nonneg (admit _ (NamedTest.hosted_graph (sub hr hq))
      (Finset.ssubset_iff_subset_ne.mpr ⟨merge_live_subset hq,
        fun he => merge_absent_center hq ((show P.live = Q.live from he.symm) ▸ vl)⟩))
  obtain ⟨H,le,h⟩ := extract_zero L R _ incl zero pos
  refine ⟨H,le,h,sub h.rimBelow le,removed_end_essential w le h.rimBelow h.zero vl,
    kept_end_essential w le h.rimBelow h.zero rim ha hb vl al va.ne,?_⟩
  intro x hx hi
  exact h.degree_ge_five rim hx hi ((NamedTest.hosted_graph (sub h.rimBelow le)).canRepeat
    (off hi) hx H.graph.irrefl (merge_live_subset le) admit)

theorem MinimalZero.pin [dec : DecidableEq V] {L : StarEvaluation V} (w : MinimalZero L R P) (g : Supported.{u} P.graph r P.live)
    (rim : R.live = L.rim) (rr : ∀ i, r i ∈ L.rim)
    (admit : ∀ t : NamedTest V, t.Hosted.{u} r → t.live ⊂ P.live → L.admissible t)
    (hv : v ∉ L.rim) (ha : a ∉ L.rim) (hb : b ∉ L.rim)
    (ab : a ≠ b) (va : P.graph.Adj v a) (vb : P.graph.Adj v b)
    (five : (P.test.neighbors v).card = 5) (nonadj : ¬ P.graph.Adj a b) :
    Nonempty (PinResult.{u} L r R P v a b) := by
  have eq : dec = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst dec
  exact w.pinClassical g rim rr admit hv ha hb ab va vb five nonadj

end FiveMinus.Discharge.SupportedGraph
