module

public import FiveMinus.TriangulationMap
public import FiveMinus.PlaneMapDisc

@[expose] public section

/-! Orienting triangular faces by the two-sheeted rotation system. -/

noncomputable section

namespace FiveMinus.PlaneMap

open Equiv Equiv.Perm SimpleGraph Function MulAction
open scoped Classical BigOperators

universe u v

variable {V : Type u} {G : SimpleGraph V}

/-- The face in each sector from a dart to its next dart in the vertex rotation.
At opposite ends of an edge the two incident faces agree as an unordered pair. -/
structure TriangularSectors (R : DartRotation G) (F : Type v) where
  sector : G.Dart → F
  distinct : ∀ a, sector (R.rot.symm a) ≠ sector a
  sides : ∀ a,
    (sector a = sector a.symm ∧ sector (R.rot.symm a) = sector (R.rot.symm a.symm)) ∨
    (sector a = sector (R.rot.symm a.symm) ∧ sector (R.rot.symm a) = sector a.symm)
  boundary : F → Finset V
  boundary_card : ∀ f, (boundary f).card ≤ 3
  tail_mem : ∀ a, a.fst ∈ boundary (sector a) ∧ a.fst ∈ boundary (sector (R.rot.symm a))
  head_mem : ∀ a, a.snd ∈ boundary (sector a) ∧ a.snd ∈ boundary (sector (R.rot.symm a))

namespace TriangularSectors

variable {R : DartRotation G} {F : Type v} (S : TriangularSectors R F)

abbrev Darts (G : SimpleGraph V) := G.Dart × Bool

def sideEquiv : Darts G ≃ G.Dart ⊕ G.Dart where
  toFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  invFun s := s.elim (·, false) (·, true)
  left_inv := by rintro ⟨a, b⟩; cases b <;> rfl
  right_inv := by rintro (a | a) <;> rfl

def coverRot (R : DartRotation G) : Perm (Darts G) :=
  sideEquiv.symm.permCongr (Equiv.Perm.sumCongr R.rot.symm R.rot)

@[simp] private theorem coverRot_true (a : G.Dart) : coverRot R (a, true) = (R.rot a, true) := rfl
@[simp] private theorem coverRot_false (a : G.Dart) : coverRot R (a, false) = (R.rot.symm a, false) := rfl

def coverRev (d : Darts G) : Darts G :=
  (d.1.symm, if S.sector d.1 = S.sector d.1.symm then !d.2 else d.2)

theorem coverRev_invol : Involutive S.coverRev := by
  rintro ⟨a, b⟩
  by_cases h : S.sector a = S.sector a.symm
  · simp only [coverRev, Dart.symm_symm, ite_eq_left h, ite_eq_left h.symm, Bool.not_not]
  · simp only [coverRev, Dart.symm_symm, ite_eq_right h, ite_eq_right (Ne.symm h)]

def cover : RotationSystem (G.Dart × Bool) where
  rot := coverRot R
  rev := ⟨S.coverRev, S.coverRev, S.coverRev_invol, S.coverRev_invol⟩
  rev_invol := S.coverRev_invol
  rev_ne := fun d h => d.1.symm_ne (congrArg Prod.fst h)

@[simp] theorem cover_rev_fst (d : Darts G) : (S.cover.rev d).1 = d.1.symm := rfl

private def label (p : Darts G) : F :=
  if p.2 then S.sector (R.rot.symm p.1) else S.sector p.1

private theorem label_injective_at (a : G.Dart) : Injective (fun b => S.label (a, b)) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (S.distinct a h.symm).elim
  · exact (S.distinct a h).elim
  · rfl

private theorem label_facePerm (p : Darts G) : S.label (S.cover.facePerm p) = S.label p := by
  obtain ⟨a, b⟩ := p
  change S.label (coverRot R (S.coverRev (a,b))) = S.label (a,b)
  rcases S.sides a with aligned | crossed
  · cases b <;> simp [coverRev, label, aligned.1, aligned.2]
  · have neq : S.sector a ≠ S.sector a.symm := crossed.1.trans_ne (S.distinct a.symm)
    have hrev : S.coverRev (a,b) = (a.symm,b) := by unfold coverRev; rw [ite_eq_right neq]
    rw [hrev]
    cases b <;> simp [label, crossed.1, crossed.2]

private theorem sameCycle_coverRot {p q : Darts G} :
    S.cover.rot.SameCycle p q ↔ p.1.fst = q.1.fst ∧ p.2 = q.2 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, e⟩ := q
  change (coverRot R).SameCycle (a,b) (c,e) ↔ _
  rw [coverRot, sameCycle_permCongr_iff, Equiv.symm_symm]
  cases b <;> cases e
  · change (Equiv.Perm.sumCongr R.rot.symm R.rot).SameCycle (Sum.inl a) (Sum.inl c) ↔ _
    rw [sameCycle_sumCongr_inl]
    exact ⟨fun h => ⟨(R.sameCycle_iff a c).mp (sameCycle_inv.mp h), rfl⟩,
      fun h => sameCycle_inv.mpr ((R.sameCycle_iff a c).mpr h.1)⟩
  · exact ⟨fun h => (not_sameCycle_sumCongr_inl_inr R.rot.symm R.rot a c h).elim, fun h => Bool.noConfusion h.2⟩
  · exact ⟨fun h => (not_sameCycle_sumCongr_inl_inr R.rot.symm R.rot c a h.symm).elim, fun h => Bool.noConfusion h.2⟩
  · simpa [sideEquiv, sameCycle_sumCongr_inr] using R.sameCycle_iff a c

private theorem facePerm_tail (p : Darts G) : (S.cover.facePerm p).1.fst = p.1.snd := by
  have h (q : Darts G) : (coverRot R q).1.fst = q.1.fst := by
    obtain ⟨a,b⟩ := q
    cases b
    · simpa only [coverRot_false, Prod.fst, apply_symm_apply] using (R.rot_fst (R.rot.symm a)).symm
    · exact R.rot_fst a
  exact (h (S.cover.rev p)).trans (congrArg (fun d : G.Dart => d.fst) (S.cover_rev_fst p))

private theorem facePerm_not_reverse (p : Darts G) : (S.cover.facePerm p).1 ≠ p.1.symm := by
  have rev := S.cover_rev_fst p
  have h (a : G.Dart) : R.rot.symm a ≠ a := fun e => S.distinct a (congrArg S.sector e)
  have h' (a : G.Dart) : R.rot a ≠ a := fun e => h a ((congrArg R.rot.symm e).symm.trans
    (R.rot.symm_apply_apply a))
  let b := (S.cover.rev p).2
  have hpair : S.cover.rev p = (p.1.symm, b) := Prod.ext rev rfl
  change (coverRot R (S.cover.rev p)).1 ≠ _
  rw [hpair]
  cases b
  · exact h _
  · exact h' _

private theorem facePerm_snd_ne_fst (p : Darts G) : (S.cover.facePerm p).1.snd ≠ p.1.fst := by
  intro h
  exact S.facePerm_not_reverse p (Dart.ext _ _ (Prod.ext (S.facePerm_tail p) h))

private theorem label_vertices (p : Darts G) :
    p.1.fst ∈ S.boundary (S.label p) ∧ p.1.snd ∈ S.boundary (S.label p) := by
  obtain ⟨a, b⟩ := p
  cases b
  · exact ⟨(S.tail_mem a).1, (S.head_mem a).1⟩
  · exact ⟨(S.tail_mem a).2, (S.head_mem a).2⟩

private theorem facePerm_thrice (p : Darts G) :
    S.cover.facePerm (S.cover.facePerm (S.cover.facePerm p)) = p := by
  let q := S.cover.facePerm p
  let r := S.cover.facePerm q
  let s := S.cover.facePerm r
  have hq : S.label q = S.label p := S.label_facePerm p
  have hr : S.label r = S.label p := (S.label_facePerm q).trans hq
  have hs : S.label s = S.label p := (S.label_facePerm r).trans hr
  have he₁ : q.1.fst = p.1.snd := S.facePerm_tail p
  have he₂ : r.1.fst = q.1.snd := S.facePerm_tail q
  have he₃ : s.1.fst = r.1.snd := S.facePerm_tail r
  have h₀ := (S.label_vertices p).1
  have h₁ := (S.label_vertices p).2
  have h₂ := (S.label_vertices q).2
  have h₃ := (S.label_vertices r).2
  rw [hq] at h₂
  rw [hr] at h₃
  have htail : r.1.snd = p.1.fst := by
    by_contra! notOld
    let T : Finset V := {p.1.fst, p.1.snd, q.1.snd, r.1.snd}
    have sub : T ⊆ S.boundary (S.label p) := by
      intro a ha
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      exacts [h₀, h₁, h₂, h₃]
    have neq₁ := p.1.fst_ne_snd
    have neq₂ : q.1.snd ≠ p.1.fst := S.facePerm_snd_ne_fst p
    have neq₃ := q.1.fst_ne_snd
    rw [he₁] at neq₃
    have neq₄ : r.1.snd ≠ q.1.fst := S.facePerm_snd_ne_fst q
    rw [he₁] at neq₄
    have neq₅ := r.1.fst_ne_snd
    rw [he₂] at neq₅
    have hcard : T.card = 4 := by
      simp [T, Finset.card_insert_of_notMem, neq₁, neq₂.symm, neq₃, neq₄.symm, neq₅, notOld.symm]
    have hle := (Finset.card_le_card sub).trans (S.boundary_card (S.label p))
    omega
  have hhead : s.1.snd = p.1.snd := by
    by_contra! notOld
    let T : Finset V := {p.1.snd, q.1.snd, r.1.snd, s.1.snd}
    have h₄ := (S.label_vertices s).2
    rw [hs] at h₄
    have sub : T ⊆ S.boundary (S.label p) := by
      intro a ha
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      exacts [h₁, h₂, h₃, h₄]
    have neq₁ := q.1.fst_ne_snd
    rw [he₁] at neq₁
    have neq₂ := p.1.snd_ne_fst
    rw [← htail] at neq₂
    have neq₃ := r.1.fst_ne_snd
    rw [he₂] at neq₃
    have neq₄ : s.1.snd ≠ r.1.fst := S.facePerm_snd_ne_fst r
    rw [he₂] at neq₄
    have neq₅ := s.1.fst_ne_snd
    rw [he₃] at neq₅
    have hcard : T.card = 4 := by
      simp [T, Finset.card_insert_of_notMem, neq₁, neq₂, neq₃, neq₄.symm, neq₅, notOld.symm]
    have hle := (Finset.card_le_card sub).trans (S.boundary_card (S.label p))
    omega
  have he : s.1 = p.1 := Dart.ext _ _ (Prod.ext (he₃.trans htail) hhead)
  have hb : s.2 = p.2 := S.label_injective_at p.1 (by
    change S.label (s.1,s.2) = S.label (p.1,p.2) at hs
    rwa [he] at hs)
  exact Prod.ext he hb

private theorem component_eq_of_same_tail {a b : Darts G}
    (h : a.1.fst = b.1.fst) (hs : a.2 = b.2) :
    S.cover.component a = S.cover.component b := by
  obtain ⟨i, rfl⟩ := S.sameCycle_coverRot.mpr ⟨h, hs⟩
  exact S.cover.component_eq_iff.mpr ⟨⟨S.cover.rot ^ i, Subgroup.zpow_mem _
    (Subgroup.subset_closure (Or.inl rfl)) i⟩, rfl⟩

private theorem follows_walk {x y : V} (w : G.Walk x y) {a b : G.Dart}
    (ha : a.fst = x) (hb : b.fst = y) (i : Bool) :
    ∃ j : Bool, S.cover.component (b,j) = S.cover.component (a,i) := by
  induction w generalizing a b i with
  | nil => exact ⟨i, S.component_eq_of_same_tail (hb.trans ha.symm) rfl⟩
  | @cons x y z h w ih =>
    let edge : G.Dart := ⟨(x,y), h⟩
    let rev := S.cover.rev (edge,i)
    have fst : rev.1.fst = y := rfl
    obtain ⟨j, hj⟩ := ih fst hb rev.2
    refine ⟨j, hj.trans ?_⟩
    exact (S.cover.component_eq_rev (edge,i)).trans (S.component_eq_of_same_tail ha.symm rfl)

private theorem cover_component_surjective (connected : G.Preconnected) (a : G.Dart) :
    Surjective (fun i : Bool => S.cover.component (a,i)) := by
  intro c
  obtain ⟨⟨b,i⟩, rfl⟩ := S.cover.component_surjective c
  obtain ⟨w⟩ := connected b.fst a.fst
  exact S.follows_walk w rfl rfl i

section Finite

variable [Fintype V]

private theorem cover_perimeter (f : S.cover.Face) : S.cover.perimeter f = 3 := by
  obtain ⟨a, rfl⟩ := S.cover.face_surjective f
  have period : IsPeriodicPt S.cover.facePerm 3 a := by
    simpa [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply'] using S.facePerm_thrice a
  have h₀ : S.cover.facePerm a ≠ a := fun h =>
    a.1.fst_ne_snd ((congrArg (fun p : Darts G => p.1.fst) h).symm.trans (S.facePerm_tail a))
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp period.minimalPeriod_dvd with h₁ | h₃
  · have h := isPeriodicPt_minimalPeriod S.cover.facePerm a
    exact (h₀ (by simpa [h₁, IsPeriodicPt, IsFixedPt] using h)).elim
  · rw [← h₃, ← S.cover.facePerm.ncard_setOf_sameCycle, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun d => S.cover.face_eq_iff.trans sameCycle_comm))

private def coverVertexVal (a : S.cover.Vertex) : V × Bool :=
  Quotient.liftOn' a (fun d => (d.1.fst,d.2))
    (fun _ _ h => Prod.ext (S.sameCycle_coverRot.mp h).1 (S.sameCycle_coverRot.mp h).2)

private def coverVertexEquiv (nonisolated : ∀ a, ∃ b, G.Adj a b) : S.cover.Vertex ≃ V × Bool :=
  Equiv.ofBijective S.coverVertexVal ⟨by
    intro a b h
    obtain ⟨a', rfl⟩ := S.cover.tail_surjective a
    obtain ⟨b', rfl⟩ := S.cover.tail_surjective b
    change (a'.1.fst, a'.2) = (b'.1.fst, b'.2) at h
    exact S.cover.tail_eq_iff.mpr (S.sameCycle_coverRot.mpr
      ⟨congrArg (fun p : V × Bool => p.1) h, congrArg (fun p : V × Bool => p.2) h⟩),
    by
      rintro ⟨a,b⟩
      obtain ⟨c, hc⟩ := nonisolated a
      exact ⟨S.cover.tail (⟨(a,c),hc⟩,b),rfl⟩⟩

private theorem cover_euler (nonisolated : ∀ a, ∃ b, G.Adj a b)
    (edges : G.edgeFinset.card + 6 = 3 * Fintype.card V) : S.cover.Euler = 4 := by
  have vertex : S.cover.vertexCount = 2 * Fintype.card V := by
    rw [S.cover.vertexCount_eq, Fintype.card_congr (S.coverVertexEquiv nonisolated),
      Fintype.card_prod, Fintype.card_bool, mul_comm]
  have edge : S.cover.edgeCount = 2 * G.edgeFinset.card := by
    have h := S.cover.card_darts
    rw [Fintype.card_prod, Fintype.card_bool, R.map.card_darts, R.edgeCount] at h
    omega
  have faces : 3 * S.cover.faceCount = 2 * S.cover.edgeCount := by
    rw [S.cover.faceCount_eq, ← S.cover.sum_perimeter]
    simp [S.cover_perimeter, mul_comm]
  unfold RotationSystem.Euler
  rw [vertex, edge]
  omega

private theorem cover_components (connected : G.Preconnected) (a : G.Dart)
    (nonisolated : ∀ a, ∃ b, G.Adj a b) (edges : G.edgeFinset.card + 6 = 3 * Fintype.card V) :
    Fintype.card S.cover.Component = 2 := by
  have upper := Fintype.card_le_of_surjective _ (S.cover_component_surjective connected a)
  rw [Fintype.card_bool] at upper
  have lower := S.cover.euler_le_twice_components
  rw [S.cover_euler nonisolated edges] at lower
  omega

private def projection (connected : G.Preconnected) (c : S.cover.Component)
    (card : Fintype.card S.cover.Component = 2) : S.cover.ComponentDarts c ≃ G.Dart :=
  Equiv.ofBijective (fun p => p.val.1) (by
    constructor
    · rintro ⟨⟨a,i⟩, ha⟩ ⟨⟨b,j⟩, hb⟩ h
      change a = b at h
      subst b
      have hinj : Injective (fun i : Bool => S.cover.component (a,i)) :=
        ((Fintype.bijective_iff_surjective_and_card _).mpr
          ⟨S.cover_component_surjective connected a, Fintype.card_bool.trans card.symm⟩).1
      exact Subtype.ext (Prod.ext rfl (hinj (ha.trans hb.symm)))
    · intro a
      obtain ⟨i, hi⟩ := S.cover_component_surjective connected a c
      exact ⟨⟨(a,i),hi⟩,rfl⟩)

private def restrictRotation (connected : G.Preconnected) (c : S.cover.Component)
    (card : Fintype.card S.cover.Component = 2) : DartRotation G := by
  let e := S.projection connected c card
  refine ⟨e.permCongr (S.cover.restrict c).rot, fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [sameCycle_permCongr]
  change (S.cover.restrict c).rot.SameCycle a b ↔ a.val.1.fst = b.val.1.fst
  rw [← (S.cover.restrict c).tail_eq_iff, S.cover.restrict_tail_eq_iff, S.cover.tail_eq_iff, S.sameCycle_coverRot]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hchoose : Injective (fun i : Bool => S.cover.component (b.val.1,i)) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨S.cover_component_surjective connected b.val.1, Fintype.card_bool.trans card.symm⟩).1
  apply hchoose
  have same := S.component_eq_of_same_tail (a := a.val) (b := (b.val.1,a.val.2)) h rfl
  exact same.symm.trans (a.property.trans b.property.symm)

private theorem restrictRotation_facePerm (connected : G.Preconnected) (c : S.cover.Component)
    (card : Fintype.card S.cover.Component = 2) :
    (S.restrictRotation connected c card).map.facePerm =
      (S.projection connected c card).permCongr (S.cover.restrict c).facePerm := by
  let e := S.projection connected c card
  have rev : (S.restrictRotation connected c card).map.rev =
      e.permCongr (S.cover.restrict c).rev := by
    apply Equiv.ext
    intro d
    obtain ⟨a, rfl⟩ := e.surjective d
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact (S.cover_rev_fst a.val).symm
  unfold RotationSystem.facePerm
  rw [rev]
  change e.permCongr (S.cover.restrict c).rot * e.permCongr (S.cover.restrict c).rev =
    e.permCongr ((S.cover.restrict c).rot * (S.cover.restrict c).rev)
  exact (permCongr_mul _ _ _).symm

private theorem restrictRotation_triangles (connected : G.Preconnected) (c : S.cover.Component)
    (card : Fintype.card S.cover.Component = 2) :
    ∀ f, (S.restrictRotation connected c card).map.perimeter f = 3 := by
  let Q := S.restrictRotation connected c card
  let e := S.projection connected c card
  intro f
  obtain ⟨a, rfl⟩ := Q.map.face_surjective f
  obtain ⟨b, rfl⟩ := e.surjective a
  have cper : (S.cover.restrict c).perimeter ((S.cover.restrict c).face b) = 3 :=
    (S.cover.restrict_perimeter c b).trans (S.cover_perimeter (S.cover.face b.val))
  have orbit (d : S.cover.ComponentDarts c) :
      (S.cover.restrict c).face d = (S.cover.restrict c).face b ↔ Q.map.face (e d) = Q.map.face (e b) := by
    rw [(S.cover.restrict c).face_eq_iff, Q.map.face_eq_iff, S.restrictRotation_facePerm]
    exact (sameCycle_permCongr _ e).symm
  exact (Fintype.card_congr (e.subtypeEquiv orbit).symm).trans cper

include S in
/-- The orientation double cover has Euler characteristic four, so the two
lifts of every dart belong to different components. Either component
therefore provides a spherical rotation on the original darts. -/
theorem spherical (connected : G.Connected) (nonisolated : ∀ a, ∃ b, G.Adj a b)
    (edges : G.edgeFinset.card + 6 = 3 * Fintype.card V) : Nonempty (SphericalTriangulation G) := by
  obtain ⟨v⟩ := connected.nonempty
  obtain ⟨w, hw⟩ := nonisolated v
  let a : G.Dart := ⟨(v,w),hw⟩
  let c := S.cover.component (a,false)
  have card := S.cover_components connected.preconnected a nonisolated edges
  let Q := S.restrictRotation connected.preconnected c card
  have triangles : ∀ f : Q.map.Face, Q.map.perimeter f = 3 :=
    S.restrictRotation_triangles connected.preconnected c card
  have nfaces : 3 * Q.map.faceCount = 2 * G.edgeFinset.card := by
    rw [Q.map.faceCount_eq, ← Q.edgeCount, ← Q.map.sum_perimeter]
    simp [triangles, mul_comm]
  refine ⟨⟨Q, nonisolated, ⟨Q.connected connected.preconnected, ?_⟩, triangles⟩⟩
  unfold RotationSystem.Euler
  rw [Q.vertexCount nonisolated, Q.edgeCount]
  omega

end Finite

end TriangularSectors

end FiveMinus.PlaneMap
