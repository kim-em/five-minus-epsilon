module

public import FiveMinus.Retention

@[expose] public section

/-! First return of the partial face permutation and the faces with no retained dart. -/

noncomputable section

open Equiv Equiv.Perm TauCeti
open scoped Classical

namespace Equiv.Perm

private theorem firstReturn_eq_of_same_excursions {A B : Type*} [Finite A] [Finite B]
    (p q : Perm (A ⊕ B)) (r : Perm A)
    (hl : ∀ a, p (.inl a) = q (.inl (r a))) (hr : ∀ b, p (.inr b) = q (.inr b)) :
    p.firstReturnInl = q.firstReturnInl * r := by
  ext a
  have trajectory (n : ℕ) (hpos : 0 < n) (hle : n ≤ q.returnTimeInl (r a)) :
      (p ^ n) (.inl a) = (q ^ n) (.inl (r a)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        change (p ^ 1) (.inl a) = (q ^ 1) (.inl (r a))
        simpa only [pow_one] using hl a
      | succ n =>
        have pos : 0 < n.succ := Nat.succ_pos n
        have lt : n.succ < q.returnTimeInl (r a) := lt_of_lt_of_le (Nat.lt_succ_self _) hle
        have next : p ((q ^ n.succ) (.inl (r a))) = q ((q ^ n.succ) (.inl (r a))) := by
          cases he : (q ^ n.succ) (.inl (r a)) with
          | inl b => exact (q.not_isLeft_pow_apply_of_lt pos lt (by rw [he]; rfl)).elim
          | inr b => exact hr b
        calc
          _ = p ((p ^ n.succ) (.inl a)) := by rw [pow_succ', Perm.mul_apply]
          _ = p ((q ^ n.succ) (.inl (r a))) := congrArg p (ih pos lt.le)
          _ = q ((q ^ n.succ) (.inl (r a))) := next
          _ = _ := by symm; rw [pow_succ', Perm.mul_apply]
  have pq : p.returnTimeInl a ≤ q.returnTimeInl (r a) := by
    refine p.returnTimeInl_le (q.returnTimeInl_pos _) ?_
    rw [trajectory _ (q.returnTimeInl_pos _) le_rfl]
    exact q.isLeft_pow_returnTimeInl_apply _
  have qp : q.returnTimeInl (r a) ≤ p.returnTimeInl a := by
    refine q.returnTimeInl_le (p.returnTimeInl_pos _) ?_
    rw [← trajectory _ (p.returnTimeInl_pos _) pq]
    exact p.isLeft_pow_returnTimeInl_apply _
  apply Sum.inl_injective (β := B)
  rw [Perm.mul_apply, p.inl_firstReturnInl_apply, q.inl_firstReturnInl_apply,
    trajectory _ (p.returnTimeInl_pos _) pq, le_antisymm pq qp]

end Equiv.Perm

namespace FiveMinus.PlaneMap.RotationSystem.Retained

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} (S : M.Retained)

private abbrev Missing := {d : D // d ∉ S.darts}

private def divide : S.Dart ⊕ S.Missing ≃ D :=
  Equiv.sumCompl (· ∈ S.darts)

private def partialFace : Perm D := M.rot * S.partialRev

private def ret : Perm (S.Dart ⊕ S.Missing) := S.divide.symm.permCongr S.partialFace

private def rot : Perm (S.Dart ⊕ S.Missing) := S.divide.symm.permCongr M.rot

private theorem ret_inl (a : S.Dart) : S.ret (.inl a) = S.rot (.inl (S.map.rev a)) := by
  apply S.divide.injective
  simp only [ret, rot, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  change M.rot (S.partialRev a.val) = M.rot (M.rev a.val)
  rw [S.partialRev_apply, ite_eq_left a.property]

omit [Fintype D] in
private theorem ret_inr (b : S.Missing) : S.ret (.inr b) = S.rot (.inr b) := by
  apply S.divide.injective
  simp only [ret, rot, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  change M.rot (S.partialRev b.val) = M.rot b.val
  rw [S.partialRev_apply, ite_eq_right b.property]

private theorem sameCycle_partialFace (a b : S.Dart) :
    S.map.facePerm.SameCycle a b ↔ S.partialFace.SameCycle a.val b.val := by
  have hr := firstReturn_eq_of_same_excursions S.ret S.rot S.map.rev S.ret_inl S.ret_inr
  change (S.rot.firstReturnInl * S.map.rev).SameCycle a b ↔ _
  rw [← hr, S.ret.sameCycle_firstReturnInl_iff]
  exact S.partialFace.sameCycle_permCongr_iff S.divide.symm

private abbrev PartialFaces := Quotient (SameCycle.setoid S.partialFace)

private def partialFaceOf (d : D) : S.PartialFaces := Quotient.mk'' d

omit [Fintype D] in
private theorem partialFaceOf_eq {a b : D} :
    S.partialFaceOf a = S.partialFaceOf b ↔ S.partialFace.SameCycle a b := Quotient.eq''

omit [Fintype D] in
private theorem missing_of_isolated (v : S.Isolated) {d : D} (h : M.tail d = v.val) :
    d ∉ S.darts :=
  fun hd => v.property ⟨⟨d,hd⟩,h⟩

omit [Fintype D] in
private theorem tail_eq_isolated_iff (v : S.Isolated) (d : D) :
    M.tail (S.partialFace d) = v.val ↔ M.tail d = v.val := by
  change M.tail (M.rot (S.partialRev d)) = _ ↔ _
  rw [M.tail_rot, S.partialRev_apply]
  by_cases hd : d ∈ S.darts
  · rw [ite_eq_left hd]
    exact iff_of_false (S.missing_of_isolated v · ((S.rev_mem d).mpr hd))
      (S.missing_of_isolated v · hd)
  · rw [ite_eq_right hd]

private theorem isolated_sameCycle_iff (v : S.Isolated) {a b : D} (ha : M.tail a = v.val) :
    S.partialFace.SameCycle a b ↔ M.tail b = v.val := by
  constructor
  · intro h
    have e := h.apply_eq_of_apply_eq (f := fun d => M.tail d = v.val)
      (fun d => propext (S.tail_eq_isolated_iff v d))
    exact e ▸ ha
  · intro hb
    obtain ⟨n, rfl⟩ := (M.tail_eq_iff.mp (ha.trans hb.symm)).exists_nat_pow_eq
    clear hb
    suffices (S.partialFace ^ n) a = (M.rot ^ n) a by
      rw [← this]
      exact sameCycle_pow_right.mpr (SameCycle.refl _ _)
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : M.tail ((M.rot ^ n) a) = v.val :=
        ((sameCycle_pow_right.mpr (SameCycle.refl M.rot a)).apply_eq_of_apply_eq M.tail_rot).symm.trans ha
      simp only [pow_succ', Perm.mul_apply, ih]
      change M.rot (S.partialRev ((M.rot ^ n) a)) = M.rot ((M.rot ^ n) a)
      rw [S.partialRev_apply, ite_eq_right (S.missing_of_isolated v ht)]

private def applyFace : S.map.Face → S.PartialFaces :=
  Quotient.lift (fun d : S.Dart => S.partialFaceOf d.val)
    (fun a b h => S.partialFaceOf_eq.mpr ((S.sameCycle_partialFace a b).mp h))

private def rep (v : S.Isolated) : D := Classical.choose (M.tail_surjective v.val)

omit [Fintype D] in
private theorem tail_rep (v : S.Isolated) : M.tail (S.rep v) = v.val :=
  Classical.choose_spec (M.tail_surjective v.val)

private def applyIsolated (v : S.Isolated) : S.PartialFaces := S.partialFaceOf (S.rep v)

private theorem faceIsolated_injective :
    Function.Injective (Sum.elim S.applyFace S.applyIsolated) := by
  intro x y h
  cases x with
  | inl f =>
    obtain ⟨a,rfl⟩ := S.map.face_surjective f
    cases y with
    | inl g =>
      obtain ⟨b,rfl⟩ := S.map.face_surjective g
      apply congrArg Sum.inl
      apply S.map.face_eq_iff.mpr
      exact (S.sameCycle_partialFace a b).mpr (S.partialFaceOf_eq.mp h)
    | inr v =>
      have ht := (S.isolated_sameCycle_iff v (S.tail_rep v)).mp (S.partialFaceOf_eq.mp h.symm)
      exact (S.missing_of_isolated v ht a.property).elim
  | inr v =>
    cases y with
    | inl g =>
      obtain ⟨b,rfl⟩ := S.map.face_surjective g
      have ht := (S.isolated_sameCycle_iff v (S.tail_rep v)).mp (S.partialFaceOf_eq.mp h)
      exact (S.missing_of_isolated v ht b.property).elim
    | inr w =>
      have ht := (S.isolated_sameCycle_iff v (S.tail_rep v)).mp (S.partialFaceOf_eq.mp h)
      exact congrArg Sum.inr (Subtype.ext ((S.tail_rep w).symm.trans ht).symm)

private theorem faceIsolated_surjective :
    Function.Surjective (Sum.elim S.applyFace S.applyIsolated) := by
  intro f
  obtain ⟨d,rfl⟩ := Quotient.mk''_surjective f
  change ∃ p, Sum.elim S.applyFace S.applyIsolated p = S.partialFaceOf d
  by_cases h : ∃ a : S.Dart, S.partialFace.SameCycle a.val d
  · obtain ⟨a,ha⟩ := h
    exact ⟨.inl (S.map.face a), S.partialFaceOf_eq.mpr ha⟩
  have missing {a : D} (ha : S.partialFace.SameCycle d a) : a ∉ S.darts :=
    fun hd => h ⟨⟨a,hd⟩,ha.symm⟩
  have steps (n : ℕ) : (S.partialFace ^ n) d = (M.rot ^ n) d := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Perm.mul_apply, ← ih]
      change M.rot (S.partialRev ((S.partialFace ^ n) d)) = _
      rw [S.partialRev_apply, ite_eq_right (missing (sameCycle_pow_right.mpr (SameCycle.refl _ _)))]
  have hv : ¬ ∃ a : S.Dart, M.tail a.val = M.tail d := by
    rintro ⟨a,ha⟩
    obtain ⟨n,hn⟩ := (M.tail_eq_iff.mp ha.symm).exists_nat_pow_eq
    have hn' : (S.partialFace ^ n) d = a.val := (steps n).trans hn
    exact missing (hn' ▸ sameCycle_pow_right.mpr (SameCycle.refl _ _)) a.property
  let v : S.Isolated := ⟨M.tail d,hv⟩
  exact ⟨.inr v, S.partialFaceOf_eq.mpr
    ((S.isolated_sameCycle_iff v (S.tail_rep v)).mpr rfl)⟩

/-- Each partial face either meets the retained darts or is the orbit of an isolated vertex. -/
theorem orbitCount_partialFace :
    orbitCount (M.rot * S.partialRev) = S.map.faceCount + Nat.card S.Isolated := by
  let e : S.map.Face ⊕ S.Isolated ≃ S.PartialFaces :=
    Equiv.ofBijective _ ⟨S.faceIsolated_injective,S.faceIsolated_surjective⟩
  have card := Nat.card_congr e
  rw [Nat.card_sum] at card
  rw [orbitCount_def, S.map.faceCount_eq, ← Nat.card_eq_fintype_card]
  exact card.symm

theorem orbitCount_partialFace_of_isolated_equiv {k : ℕ} (e : Fin k ≃ S.Isolated) :
    orbitCount (M.rot * S.partialRev) = S.map.faceCount + k := by
  have card : Nat.card S.Isolated = k := (Nat.card_congr e.symm).trans (by simp)
  rw [S.orbitCount_partialFace, card]

end FiveMinus.PlaneMap.RotationSystem.Retained
