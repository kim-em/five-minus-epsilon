module

public import FiveMinus.PlaneMap
public import TauCeti.GroupTheory.Perm.SigmaCongr

@[expose] public section

/-! Cutting a rotation system along a simple cycle by doubling its edges.
The original directed face walks survive, and the new darts form the two rims. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open Equiv Equiv.Perm TauCeti MulAction
open scoped Classical

universe u v

variable {D : Type u} {I : Type v} {M : RotationSystem D}

/-- Oriented darts along a simple cycle, with their cyclic successor. -/
structure Cycle (M : RotationSystem D) (I : Type v) [Fintype I] where
  next : Perm I
  next_connected : ∀ i j, next.SameCycle i j
  length : 3 ≤ Fintype.card I
  forward : I ↪ D
  distinct : Function.Injective (M.tail ∘ forward)
  path : ∀ i, M.head (forward i) = M.tail (forward (next i))
  noReverse : ∀ i j, forward i ≠ M.rev (forward j)

variable [Fintype I]

namespace Cycle

variable (C : M.Cycle I)

abbrev CutDarts (_ : M.Cycle I) := D ⊕ (I ⊕ I)

def leftRim (i : I) : C.CutDarts := .inr (.inl i)
def rightRim (i : I) : C.CutDarts := .inr (.inr i)

def exchange {A : Type*} (e : I ⊕ I ↪ A) : Perm A :=
  Perm.extendDomain (Equiv.sumComm I I) (Equiv.ofInjective e e.injective)

private theorem exchange_apply {A : Type*} (e : I ⊕ I ↪ A) (i : I ⊕ I) :
    exchange e (e i) = e ((Equiv.sumComm I I) i) :=
  Perm.extendDomain_apply_image (Equiv.sumComm I I) (Equiv.ofInjective e e.injective) i

private theorem exchange_apply_outside {A : Type*} (e : I ⊕ I ↪ A) {a : A}
    (h : a ∉ Set.range e) : exchange e a = a :=
  Perm.extendDomain_apply_not_subtype
    (Equiv.sumComm I I) (Equiv.ofInjective e e.injective) h

private theorem exchange_invol {A : Type*} (e : I ⊕ I ↪ A) :
    Function.Involutive (exchange e) := by
  intro x
  by_cases h : x ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    cases i <;> rw [exchange_apply, exchange_apply] <;> rfl
  · simp only [exchange_apply_outside e h]

def exchangeDarts : I ⊕ I ↪ C.CutDarts :=
  C.forward.sumMap ⟨Sum.inl, Sum.inl_injective⟩

def exchangeForward : Perm C.CutDarts := exchange C.exchangeDarts

private theorem exchangeForward_old (i : I) :
    C.exchangeForward (.inl (C.forward i)) = C.leftRim i :=
  exchange_apply C.exchangeDarts (.inl i)

private theorem exchangeForward_left (i : I) :
    C.exchangeForward (C.leftRim i) = .inl (C.forward i) :=
  exchange_apply C.exchangeDarts (.inr i)

private theorem exchangeForward_other {d : D} (h : d ∉ Set.range C.forward) :
    C.exchangeForward (.inl d) = .inl d := by
  apply exchange_apply_outside
  rintro ⟨i | i, hi⟩
  · exact h ⟨i, Sum.inl.inj hi⟩
  · cases hi

private theorem exchangeForward_rev (i : I) :
    C.exchangeForward (.inl (M.rev (C.forward i))) = .inl (M.rev (C.forward i)) :=
  C.exchangeForward_other (fun ⟨j, hj⟩ => C.noReverse j i hj)

private theorem exchangeForward_right (i : I) :
    C.exchangeForward (C.rightRim i) = C.rightRim i := by
  apply exchange_apply_outside
  rintro ⟨j | j, hj⟩ <;> cases hj

private theorem exchangeForward_invol : Function.Involutive C.exchangeForward :=
  exchange_invol C.exchangeDarts

def baseRev : Perm C.CutDarts := M.rev.sumCongr (Equiv.sumComm I I)

private theorem baseRev_invol : Function.Involutive C.baseRev := by
  rintro (d | (i | i))
  · exact congrArg Sum.inl (M.rev_invol d)
  · rfl
  · rfl

private theorem baseRev_ne (d : C.CutDarts) : C.baseRev d ≠ d := by
  rintro h
  rcases d with d | (i | i)
  · exact M.rev_ne d (Sum.inl.inj h)
  · cases h
  · cases h

/-- The old forward darts are exchanged with their copies before pairing the edges. -/
def cutRev : Perm C.CutDarts := C.exchangeForward.permCongr C.baseRev

private theorem cutRev_eq (d : C.CutDarts) :
    C.cutRev d = C.exchangeForward (C.baseRev (C.exchangeForward d)) := by
  unfold cutRev
  have h : C.exchangeForward.symm d = C.exchangeForward d := C.exchangeForward.injective (by
    rw [Equiv.apply_symm_apply, C.exchangeForward_invol])
  rw [Equiv.permCongr_apply, h]

@[simp] theorem cutRev_forward (i : I) : C.cutRev (.inl (C.forward i)) = C.rightRim i := by
  rw [C.cutRev_eq, C.exchangeForward_old]
  exact C.exchangeForward_right i

@[simp] theorem cutRev_reverse (i : I) :
    C.cutRev (.inl (M.rev (C.forward i))) = C.leftRim i := by
  rw [C.cutRev_eq, C.exchangeForward_rev]
  change C.exchangeForward (.inl (M.rev (M.rev (C.forward i)))) = C.leftRim i
  rw [M.rev_invol, C.exchangeForward_old]

@[simp] theorem cutRev_left (i : I) :
    C.cutRev (C.leftRim i) = .inl (M.rev (C.forward i)) := by
  rw [C.cutRev_eq, C.exchangeForward_left]
  exact C.exchangeForward_rev i

@[simp] theorem cutRev_right (i : I) :
    C.cutRev (C.rightRim i) = .inl (C.forward i) := by
  rw [C.cutRev_eq, C.exchangeForward_right]
  exact C.exchangeForward_left i

theorem cutRev_other {d : D} (hf : d ∉ Set.range C.forward)
    (hr : M.rev d ∉ Set.range C.forward) : C.cutRev (.inl d) = .inl (M.rev d) := by
  rw [C.cutRev_eq, C.exchangeForward_other hf]
  exact C.exchangeForward_other hr

theorem cutRev_invol : Function.Involutive C.cutRev := by
  intro d
  simp only [C.cutRev_eq]
  rw [C.exchangeForward_invol, C.baseRev_invol, C.exchangeForward_invol]

theorem cutRev_ne (d : C.CutDarts) : C.cutRev d ≠ d := by
  rw [C.cutRev_eq]
  intro h
  have h' := congrArg C.exchangeForward h
  rw [C.exchangeForward_invol] at h'
  exact C.baseRev_ne _ h'

/-- Keep the old faces, and run the two new rims in opposite directions. -/
def cutFace : Perm C.CutDarts := M.facePerm.sumCongr (C.next.sumCongr C.next.symm)

def cut : RotationSystem C.CutDarts where
  rot := C.cutFace * C.cutRev
  rev := C.cutRev
  rev_invol := C.cutRev_invol
  rev_ne := C.cutRev_ne

@[simp] theorem facePerm_cut : C.cut.facePerm = C.cutFace := by
  change (C.cutFace * C.cutRev) * C.cutRev = C.cutFace
  ext d
  simp only [Perm.mul_apply]
  rw [C.cutRev_invol]

@[simp] theorem cutFace_old (d : D) : C.cutFace (.inl d) = .inl (M.facePerm d) := rfl
@[simp] theorem cutFace_left (i : I) : C.cutFace (C.leftRim i) = C.leftRim (C.next i) := rfl
@[simp] theorem cutFace_right (i : I) :
    C.cutFace (C.rightRim i) = C.rightRim (C.next.symm i) := rfl

@[simp] theorem cutRot_forward (i : I) :
    C.cut.rot (.inl (C.forward i)) = C.rightRim (C.next.symm i) :=
  (congrArg C.cutFace (C.cutRev_forward i)).trans (C.cutFace_right i)

@[simp] theorem cutRot_reverse (i : I) :
    C.cut.rot (.inl (M.rev (C.forward i))) = C.leftRim (C.next i) :=
  (congrArg C.cutFace (C.cutRev_reverse i)).trans (C.cutFace_left i)

@[simp] theorem cutRot_left (i : I) :
    C.cut.rot (C.leftRim i) = .inl (M.rot (C.forward i)) := by
  change C.cutFace (C.cutRev (C.leftRim i)) = _
  rw [cutRev_left, cutFace_old]
  simp only [facePerm, Perm.mul_apply, M.rev_invol _]

@[simp] theorem cutRot_right (i : I) :
    C.cut.rot (C.rightRim i) = .inl (M.rot (M.rev (C.forward i))) :=
  (congrArg C.cutFace (C.cutRev_right i)).trans (C.cutFace_old (C.forward i))

theorem cutRot_other {d : D} (hf : d ∉ Set.range C.forward)
    (hr : M.rev d ∉ Set.range C.forward) : C.cut.rot (.inl d) = .inl (M.rot d) := by
  change C.cutFace (C.cutRev (.inl d)) = _
  rw [C.cutRev_other hf hr, cutFace_old]
  simp only [facePerm, Perm.mul_apply, M.rev_invol _]

/-- The incoming cycle dart at the tail of the outgoing dart indexed by `i`. -/
def incoming (i : I) : D := M.rev (C.forward (C.next.symm i))

@[simp] theorem tail_incoming (i : I) : M.tail (C.incoming i) = M.tail (C.forward i) := by
  simpa only [head, incoming, Equiv.apply_symm_apply] using C.path (C.next.symm i)

private theorem incoming_injective : Function.Injective C.incoming :=
  M.rev.injective.comp (C.forward.injective.comp C.next.symm.injective)

private theorem forward_ne_incoming (i j : I) : C.forward i ≠ C.incoming j :=
  C.noReverse i (C.next.symm j)

def cornerDarts : I ⊕ I ↪ D :=
  ⟨Sum.elim C.forward C.incoming, by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (C.forward.injective h)
    · exact (C.forward_ne_incoming i j h).elim
    · exact (C.forward_ne_incoming j i h.symm).elim
    · exact congrArg Sum.inr (C.incoming_injective h)⟩

/-- Interchange the incoming and outgoing dart at each vertex on the cycle. -/
def cornerPerm : Perm D := exchange C.cornerDarts

@[simp] theorem cornerPerm_forward (i : I) :
    C.cornerPerm (C.forward i) = C.incoming i := exchange_apply C.cornerDarts (.inl i)

@[simp] theorem cornerPerm_incoming (i : I) :
    C.cornerPerm (C.incoming i) = C.forward i := exchange_apply C.cornerDarts (.inr i)

theorem cornerPerm_other {d : D} (hf : d ∉ Set.range C.forward)
    (hi : d ∉ Set.range C.incoming) : C.cornerPerm d = d := by
  apply exchange_apply_outside
  rintro ⟨i | i, he⟩
  · exact hf ⟨i, he⟩
  · exact hi ⟨i, he⟩

theorem cutRot_other' {d : D} (hf : d ∉ Set.range C.forward)
    (hi : d ∉ Set.range C.incoming) : C.cut.rot (.inl d) = .inl (M.rot d) := by
  apply C.cutRot_other hf
  rintro ⟨i, he⟩
  apply hi
  exact ⟨C.next i, by
    unfold incoming
    rw [Equiv.symm_apply_apply, he, M.rev_invol]⟩

@[simp] theorem cutRot_incoming (i : I) :
    C.cut.rot (.inl (C.incoming i)) = C.leftRim i := by
  simpa only [incoming, Equiv.apply_symm_apply] using C.cutRot_reverse (C.next.symm i)

/-- The first-return permutation on the old darts after cutting. -/
def firstReturn : Perm D := M.rot * C.cornerPerm

def retractDart : C.CutDarts → D
  | .inl d => d
  | .inr (.inl i) => C.incoming i
  | .inr (.inr i) => C.forward (C.next i)

private theorem sameCycle_step {A : Type*} (p : Perm A) (a : A) : p.SameCycle a (p a) :=
  ⟨1, by simp⟩

private theorem retractDart_step (d : C.CutDarts) :
    C.firstReturn.SameCycle (C.retractDart d) (C.retractDart (C.cut.rot d)) := by
  rcases d with d | (i | i)
  · by_cases hf : d ∈ Set.range C.forward
    · obtain ⟨i, rfl⟩ := hf
      show C.firstReturn.SameCycle (C.forward i) (C.retractDart (C.cut.rot (.inl (C.forward i))))
      rw [C.cutRot_forward]
      change C.firstReturn.SameCycle (C.forward i) (C.forward (C.next (C.next.symm i)))
      rw [Equiv.apply_symm_apply]
    · by_cases hi : d ∈ Set.range C.incoming
      · obtain ⟨i, rfl⟩ := hi
        show C.firstReturn.SameCycle (C.incoming i) (C.retractDart (C.cut.rot (.inl (C.incoming i))))
        rw [C.cutRot_incoming]
        exact SameCycle.refl _ _
      · change C.firstReturn.SameCycle d (C.retractDart (C.cut.rot (.inl d)))
        rw [C.cutRot_other' hf hi]
        simpa only [retractDart, firstReturn, Perm.mul_apply, C.cornerPerm_other hf hi] using
          sameCycle_step C.firstReturn d
  · change C.firstReturn.SameCycle (C.incoming i) (C.retractDart (C.cut.rot (C.leftRim i)))
    rw [C.cutRot_left]
    simpa only [retractDart, firstReturn, Perm.mul_apply, cornerPerm_incoming] using
      sameCycle_step C.firstReturn (C.incoming i)
  · change C.firstReturn.SameCycle (C.forward (C.next i)) (C.retractDart (C.cut.rot (C.rightRim i)))
    rw [C.cutRot_right]
    simpa only [retractDart, firstReturn, Perm.mul_apply, cornerPerm_forward, incoming,
      Equiv.symm_apply_apply]
      using sameCycle_step C.firstReturn (C.forward (C.next i))

private theorem firstReturn_step (d : D) :
    C.cut.rot.SameCycle (.inl d) (.inl (C.firstReturn d)) := by
  by_cases hf : d ∈ Set.range C.forward
  · obtain ⟨i, rfl⟩ := hf
    have h1 := sameCycle_step C.cut.rot (.inl (C.forward i))
    rw [C.cutRot_forward] at h1
    have h2 := sameCycle_step C.cut.rot (C.rightRim (C.next.symm i))
    rw [C.cutRot_right] at h2
    simpa only [firstReturn, Perm.mul_apply, cornerPerm_forward, incoming] using h1.trans h2
  · by_cases hi : d ∈ Set.range C.incoming
    · obtain ⟨i, rfl⟩ := hi
      have h1 := sameCycle_step C.cut.rot (.inl (C.incoming i))
      rw [C.cutRot_incoming] at h1
      have h2 := sameCycle_step C.cut.rot (C.leftRim i)
      rw [C.cutRot_left] at h2
      simpa only [firstReturn, Perm.mul_apply, cornerPerm_incoming] using h1.trans h2
    · simpa only [C.cutRot_other' hf hi, firstReturn, Perm.mul_apply, C.cornerPerm_other hf hi]
        using sameCycle_step C.cut.rot (.inl d)

private theorem retractDart_sameCycle (d : C.CutDarts) :
    C.cut.rot.SameCycle (.inl (C.retractDart d)) d := by
  rcases d with d | (i | i)
  · exact SameCycle.refl _ _
  · simpa only [retractDart, leftRim, cutRot_incoming] using
      sameCycle_step C.cut.rot (.inl (C.incoming i))
  · simpa only [retractDart, rightRim, cutRot_forward, Equiv.symm_apply_apply] using
      sameCycle_step C.cut.rot (.inl (C.forward (C.next i)))

private def firstReturnEquiv : Quotient (SameCycle.setoid C.firstReturn) ≃ C.cut.Vertex where
  toFun := Quotient.map Sum.inl
    (fun _ _ h => SameCycle.map_of_forall_sameCycle_apply C.firstReturn_step h)
  invFun := Quotient.map C.retractDart
    (fun _ _ h => SameCycle.map_of_forall_sameCycle_apply C.retractDart_step h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn
    rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d => exact Quotient.sound (C.retractDart_sameCycle d)

@[simp] theorem tail_cornerPerm (d : D) : M.tail (C.cornerPerm d) = M.tail d := by
  by_cases hf : d ∈ Set.range C.forward
  · obtain ⟨i, rfl⟩ := hf
    rw [C.cornerPerm_forward, C.tail_incoming]
  · by_cases hi : d ∈ Set.range C.incoming
    · obtain ⟨i, rfl⟩ := hi
      rw [C.cornerPerm_incoming, C.tail_incoming]
    · rw [C.cornerPerm_other hf hi]

theorem tail_firstReturn (d : D) : M.tail (C.firstReturn d) = M.tail d := by
  simp only [firstReturn, Perm.mul_apply, M.tail_rot, C.tail_cornerPerm]

private def oldStar (v : M.Vertex) : Perm {d // M.tail d = v} :=
  M.rot.subtypePerm (by simp)

private def newStar (v : M.Vertex) : Perm {d // M.tail d = v} :=
  C.firstReturn.subtypePerm (fun d => by rw [C.tail_firstReturn])

private theorem oldStar_count (v : M.Vertex) : orbitCount (oldStar v) = 1 := by
  let : Nonempty {d // M.tail d = v} := by
    obtain ⟨d, hd⟩ := M.tail_surjective v
    exact ⟨⟨d, hd⟩⟩
  apply orbitCount_eq_one_of_forall_sameCycle
  intro x y
  change (M.rot.subtypePerm _).SameCycle x y
  exact sameCycle_subtypePerm.mpr (M.tail_eq_iff.mp (x.property.trans y.property.symm))

private theorem newStar_eq_of_onCycle (i : I) :
    C.newStar (M.tail (C.forward i)) =
      oldStar (M.tail (C.forward i)) * swap ⟨C.forward i, rfl⟩ ⟨C.incoming i, C.tail_incoming i⟩ := by
  ext x
  change M.rot (C.cornerPerm x.val) =
    M.rot (swap (⟨C.forward i, rfl⟩ : {d // M.tail d = M.tail (C.forward i)})
      ⟨C.incoming i, C.tail_incoming i⟩ x).val
  congr 1
  by_cases hf : x.val ∈ Set.range C.forward
  · obtain ⟨j, hj⟩ := hf
    have e := C.distinct (hj ▸ x.property)
    subst j
    have hx : x = ⟨C.forward i, rfl⟩ := Subtype.ext hj.symm
    rw [hx, swap_apply_left, C.cornerPerm_forward]
  · by_cases hi : x.val ∈ Set.range C.incoming
    · obtain ⟨j, hj⟩ := hi
      have e := C.distinct ((C.tail_incoming j).symm.trans (hj ▸ x.property))
      subst j
      have hx : x = ⟨C.incoming i, C.tail_incoming i⟩ := Subtype.ext hj.symm
      rw [hx, swap_apply_right, C.cornerPerm_incoming]
    · rw [C.cornerPerm_other hf hi, swap_apply_of_ne_of_ne]
      · exact fun h => hf ⟨i, (congrArg Subtype.val h).symm⟩
      · exact fun h => hi ⟨i, (congrArg Subtype.val h).symm⟩

private theorem newStar_count_of_onCycle [Finite D] (i : I) :
    orbitCount (C.newStar (M.tail (C.forward i))) = 2 := by
  rw [C.newStar_eq_of_onCycle]
  have he : (⟨C.forward i, rfl⟩ : {d // M.tail d = M.tail (C.forward i)}) ≠
      ⟨C.incoming i, C.tail_incoming i⟩ :=
    fun h => C.forward_ne_incoming i i (congrArg Subtype.val h)
  have hs : (oldStar (M.tail (C.forward i))).SameCycle
      ⟨C.forward i, rfl⟩ ⟨C.incoming i, C.tail_incoming i⟩ :=
    sameCycle_subtypePerm.mpr (M.tail_eq_iff.mp (C.tail_incoming i).symm)
  rw [orbitCount_mul_swap_of_sameCycle he hs, oldStar_count]

private theorem newStar_eq_of_offCycle {v : M.Vertex}
    (hv : v ∉ Set.range (M.tail ∘ C.forward)) : C.newStar v = oldStar v := by
  ext x
  change M.rot (C.cornerPerm x.val) = M.rot x.val
  congr 1
  apply C.cornerPerm_other
  · rintro ⟨i, hi⟩
    exact hv ⟨i, (congrArg M.tail hi).trans x.property⟩
  · rintro ⟨i, hi⟩
    exact hv ⟨i, (C.tail_incoming i).symm.trans (hi ▸ x.property)⟩

theorem cut_vertexCount [Fintype D] : C.cut.vertexCount = M.vertexCount + Fintype.card I := by
  change orbitCount C.cut.rot = orbitCount M.rot + Fintype.card I
  rw [show orbitCount C.cut.rot = orbitCount C.firstReturn by
    simpa only [orbitCount_def] using (Nat.card_congr C.firstReturnEquiv).symm]
  rw [orbitCount_eq_sum_fibers C.firstReturn M.tail C.tail_firstReturn,
    orbitCount_eq_sum_fibers M.rot M.tail M.tail_rot]
  let rim : Finset M.Vertex := Finset.univ.image (M.tail ∘ C.forward)
  have hmem (v : M.Vertex) : v ∈ rim ↔ v ∈ Set.range (M.tail ∘ C.forward) := by
    simp [rim, Set.mem_range]
  have hcard : rim.card = Fintype.card I := by
    simp only [rim, Finset.card_image_of_injective _ C.distinct, Finset.card_univ]
  change (∑ v, orbitCount (C.newStar v)) = (∑ v, orbitCount (oldStar v)) + Fintype.card I
  rw [← hcard, ← show (Finset.univ.filter fun v => v ∈ rim) = rim by ext; simp,
    Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [oldStar_count]
  by_cases h : v ∈ rim
  · obtain ⟨i, rfl⟩ := (hmem v).mp h
    rw [ite_eq_left h]
    exact C.newStar_count_of_onCycle i
  · rw [ite_eq_right h, C.newStar_eq_of_offCycle (mt (hmem v).mpr h), oldStar_count]

theorem cut_faceCount [Fintype D] : C.cut.faceCount = M.faceCount + 2 := by
  have hn : Nonempty I := Fintype.card_pos_iff.mp (by have := C.length; omega)
  have ho := orbitCount_eq_one_of_forall_sameCycle C.next_connected
  unfold faceCount
  rw [facePerm_cut, cutFace, Perm.orbitCount_sumCongr, Perm.orbitCount_sumCongr]
  change orbitCount M.facePerm + (orbitCount C.next + orbitCount C.next⁻¹) =
    orbitCount M.facePerm + 2
  rw [orbitCount_inv, ho]

theorem cut_edgeCount [Fintype D] : C.cut.edgeCount = M.edgeCount + Fintype.card I := by
  have old := M.card_darts
  have new := C.cut.card_darts
  simp only [Fintype.card_sum] at new
  omega

theorem cut_euler [Fintype D] : C.cut.Euler = M.Euler + 2 := by
  simp only [Euler, C.cut_vertexCount, C.cut_edgeCount, C.cut_faceCount, Nat.cast_add]
  omega

theorem leftRim_sameFace (i j : I) : C.cut.facePerm.SameCycle (C.leftRim i) (C.leftRim j) := by
  rw [facePerm_cut, cutFace, leftRim, leftRim, sameCycle_sumCongr_inr, sameCycle_sumCongr_inl]
  exact C.next_connected i j

theorem rightRim_sameFace (i j : I) : C.cut.facePerm.SameCycle (C.rightRim i) (C.rightRim j) := by
  rw [facePerm_cut, cutFace, rightRim, rightRim, sameCycle_sumCongr_inr, sameCycle_sumCongr_inr]
  exact (C.next_connected i j).inv

theorem original_sameFace_iff {a b : D} :
    C.cut.face (.inl a) = C.cut.face (.inl b) ↔ M.face a = M.face b := by
  rw [C.cut.face_eq_iff, M.face_eq_iff, facePerm_cut, cutFace, sameCycle_sumCongr_inl]

theorem leftRim_face_iff (i : I) {d : C.CutDarts} :
    C.cut.face d = C.cut.face (C.leftRim i) ↔ ∃ j, C.leftRim j = d := by
  constructor
  · intro hd
    have h := C.cut.face_eq_iff.mp hd
    rw [facePerm_cut, cutFace] at h
    rcases d with d | (j | j)
    · exact (not_sameCycle_sumCongr_inl_inr _ _ _ _ h).elim
    · exact ⟨j, rfl⟩
    · have h' := sameCycle_sumCongr_inr.mp h
      exact (not_sameCycle_sumCongr_inl_inr _ _ _ _ h'.symm).elim
  · rintro ⟨j, rfl⟩
    exact C.cut.face_eq_iff.mpr (C.leftRim_sameFace j i)

theorem rightRim_face_iff (i : I) {d : C.CutDarts} :
    C.cut.face d = C.cut.face (C.rightRim i) ↔ ∃ j, C.rightRim j = d := by
  constructor
  · intro hd
    have h := C.cut.face_eq_iff.mp hd
    rw [facePerm_cut, cutFace] at h
    rcases d with d | (j | j)
    · exact (not_sameCycle_sumCongr_inl_inr _ _ _ _ h).elim
    · have h' := sameCycle_sumCongr_inr.mp h
      exact (not_sameCycle_sumCongr_inl_inr _ _ _ _ h').elim
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact C.cut.face_eq_iff.mpr (C.rightRim_sameFace j i)

theorem original_perimeter [Fintype D] (d : D) :
    C.cut.perimeter (C.cut.face (.inl d)) = M.perimeter (M.face d) := by
  apply Fintype.card_congr
  symm
  refine Equiv.ofBijective (fun a : {a // M.face a = M.face d} =>
    ⟨Sum.inl a.val, C.original_sameFace_iff.mpr a.property⟩) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  · rintro ⟨a, ha⟩
    rcases a with a | (i | i)
    · exact ⟨⟨a, C.original_sameFace_iff.mp ha⟩, rfl⟩
    · obtain ⟨j, h⟩ := (C.leftRim_face_iff i).mp ha.symm
      cases h
    · obtain ⟨j, h⟩ := (C.rightRim_face_iff i).mp ha.symm
      cases h

theorem leftRim_perimeter [Fintype D] (i : I) :
    C.cut.perimeter (C.cut.face (C.leftRim i)) = Fintype.card I := by
  apply Fintype.card_congr
  exact (Equiv.ofBijective (fun j => ⟨C.leftRim j, C.cut.face_eq_iff.mpr
    (C.leftRim_sameFace j i)⟩) (by
      refine ⟨?_, ?_⟩
      · intro j k h
        exact Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))
      · rintro ⟨d, hd⟩
        obtain ⟨j, rfl⟩ := (C.leftRim_face_iff i).mp hd
        exact ⟨j, rfl⟩)).symm

theorem rightRim_perimeter [Fintype D] (i : I) :
    C.cut.perimeter (C.cut.face (C.rightRim i)) = Fintype.card I := by
  apply Fintype.card_congr
  exact (Equiv.ofBijective (fun j => ⟨C.rightRim j, C.cut.face_eq_iff.mpr
    (C.rightRim_sameFace j i)⟩) (by
      refine ⟨?_, ?_⟩
      · intro j k h
        exact Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
      · rintro ⟨d, hd⟩
        obtain ⟨j, rfl⟩ := (C.rightRim_face_iff i).mp hd
        exact ⟨j, rfl⟩)).symm

def originalTail : C.CutDarts → M.Vertex := M.tail ∘ C.retractDart

theorem originalTail_rot (d : C.CutDarts) :
    C.originalTail (C.cut.rot d) = C.originalTail d :=
  ((C.retractDart_step d).apply_eq_of_apply_eq C.tail_firstReturn).symm

theorem leftRim_simple (i : I) : C.cut.SimpleFace (C.cut.face (C.leftRim i)) := by
  intro d e hd he h
  obtain ⟨j, rfl⟩ := (C.leftRim_face_iff i).mp hd
  obtain ⟨k, rfl⟩ := (C.leftRim_face_iff i).mp he
  have hh := (C.cut.tail_eq_iff.mp h).apply_eq_of_apply_eq C.originalTail_rot
  change M.tail (C.incoming j) = M.tail (C.incoming k) at hh
  rw [C.tail_incoming, C.tail_incoming] at hh
  exact congrArg C.leftRim (C.distinct hh)

theorem rightRim_simple (i : I) : C.cut.SimpleFace (C.cut.face (C.rightRim i)) := by
  intro d e hd he h
  obtain ⟨j, rfl⟩ := (C.rightRim_face_iff i).mp hd
  obtain ⟨k, rfl⟩ := (C.rightRim_face_iff i).mp he
  have hh := (C.cut.tail_eq_iff.mp h).apply_eq_of_apply_eq C.originalTail_rot
  change M.tail (C.forward (C.next j)) = M.tail (C.forward (C.next k)) at hh
  exact congrArg C.rightRim (C.next.injective (C.distinct hh))

/-- A dart is in a component attached to at least one boundary dart. -/
def TouchesRim (d : C.CutDarts) : Prop :=
  ∃ i, C.cut.component d = C.cut.component (C.leftRim i) ∨
    C.cut.component d = C.cut.component (C.rightRim i)

private theorem touches_congr {a b : C.CutDarts} (h : C.cut.component a = C.cut.component b) :
    C.TouchesRim a ↔ C.TouchesRim b := by
  unfold TouchesRim
  rw [h]

private theorem touches_forward (i : I) : C.TouchesRim (.inl (C.forward i)) := by
  refine ⟨i, Or.inr ?_⟩
  have h := C.cut.component_eq_rev (.inl (C.forward i))
  change C.cut.component (C.cutRev (.inl (C.forward i))) = _ at h
  exact ((congrArg C.cut.component (C.cutRev_forward i)).symm.trans h).symm

private theorem touches_reverse (i : I) : C.TouchesRim (.inl (M.rev (C.forward i))) := by
  refine ⟨i, Or.inl ?_⟩
  have h := C.cut.component_eq_rev (.inl (M.rev (C.forward i)))
  change C.cut.component (C.cutRev (.inl (M.rev (C.forward i)))) = _ at h
  exact ((congrArg C.cut.component (C.cutRev_reverse i)).symm.trans h).symm

private theorem touches_rot (d : D) :
    C.TouchesRim (.inl (M.rot d)) = C.TouchesRim (.inl d) := by
  apply propext
  by_cases h : d ∈ Set.range C.forward
  · obtain ⟨i, rfl⟩ := h
    refine iff_of_true ?_ (C.touches_forward i)
    rw [← C.cutRot_left]
    exact (C.touches_congr (C.cut.component_eq_rot _)).mpr ⟨i, Or.inl rfl⟩
  · by_cases h' : d ∈ Set.range C.incoming
    · obtain ⟨i, rfl⟩ := h'
      refine iff_of_true ?_ (C.touches_reverse (C.next.symm i))
      rw [incoming, ← C.cutRot_right]
      exact (C.touches_congr (C.cut.component_eq_rot _)).mpr ⟨_, Or.inr rfl⟩
    · rw [← C.cutRot_other' h h']
      exact C.touches_congr (C.cut.component_eq_rot _)

private theorem touches_rev (d : D) :
    C.TouchesRim (.inl (M.rev d)) = C.TouchesRim (.inl d) := by
  apply propext
  by_cases h : d ∈ Set.range C.forward
  · obtain ⟨i, rfl⟩ := h
    exact iff_of_true (C.touches_reverse i) (C.touches_forward i)
  · by_cases h' : M.rev d ∈ Set.range C.forward
    · obtain ⟨i, hi⟩ := h'
      have hd : M.rev (C.forward i) = d := by rw [hi, M.rev_invol]
      exact iff_of_true (hi ▸ C.touches_forward i) (hd ▸ C.touches_reverse i)
    · rw [← C.cutRev_other h h']
      exact C.touches_congr (C.cut.component_eq_rev _)

theorem touchesRim_of_connected (hM : M.Connected) (d : C.CutDarts) : C.TouchesRim d := by
  have hn : Nonempty I := Fintype.card_pos_iff.mp (by have := C.length; omega)
  rcases d with d | (i | i)
  · let i : I := Classical.choice hn
    have h := M.eq_of_sameComponent (f := fun a : D => C.TouchesRim (.inl a))
      C.touches_rot C.touches_rev (hM (C.forward i) d)
    exact h ▸ C.touches_forward i
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr rfl⟩

/-- Every component of a cut connected map contains one of the two new rims. -/
theorem cut_components [Fintype D] (hM : M.Connected) (i : I) (a : C.cut.Component) :
    a = C.cut.component (C.leftRim i) ∨ a = C.cut.component (C.rightRim i) := by
  obtain ⟨d, rfl⟩ := C.cut.component_surjective a
  obtain ⟨j, h | h⟩ := C.touchesRim_of_connected hM d
  · exact Or.inl (h.trans (C.cut.same_component_of_sameFace (C.leftRim_sameFace j i)))
  · exact Or.inr (h.trans (C.cut.same_component_of_sameFace (C.rightRim_sameFace j i)))

/-- Cutting a sphere along a simple cycle separates the two rim faces. -/
theorem cut_separates [Fintype D] (hM : M.Sphere) (i j : I) :
    C.cut.component (C.leftRim i) ≠ C.cut.component (C.rightRim j) := by
  intro he
  have hu (a b : C.cut.Component) : a = b := by
    have hr := C.cut.same_component_of_sameFace (C.rightRim_sameFace i j)
    have each (c : C.cut.Component) : c = C.cut.component (C.rightRim j) :=
      (C.cut_components hM.1 i c).elim (·.trans he) (·.trans hr)
    exact (each a).trans (each b).symm
  have hle := Fintype.card_le_one_iff.mpr hu
  have heuler := C.cut.euler_le_twice_components
  rw [C.cut_euler, hM.2] at heuler
  omega

theorem cut_componentCount [Fintype D] (hM : M.Sphere) (i : I) :
    Fintype.card C.cut.Component = 2 := by
  let toComponent : Bool → C.cut.Component := fun b =>
    if b then C.cut.component (C.leftRim i) else C.cut.component (C.rightRim i)
  have bij : Function.Bijective toComponent := by
    refine ⟨?_, ?_⟩
    · intro b c h
      cases b <;> cases c
      · rfl
      · exact (C.cut_separates hM i i h.symm).elim
      · exact (C.cut_separates hM i i h).elim
      · rfl
    · intro a
      rcases C.cut_components hM.1 i a with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
  exact (Fintype.card_congr (Equiv.ofBijective toComponent bij)).symm

theorem cut_component_forward (i : I) :
    C.cut.component (.inl (C.forward i)) = C.cut.component (C.rightRim i) := by
  have h := C.cut.component_eq_rev (.inl (C.forward i))
  change C.cut.component (C.cutRev (.inl (C.forward i))) = _ at h
  simpa only [C.cutRev_forward] using h.symm

theorem cut_component_incoming (i : I) :
    C.cut.component (.inl (C.incoming i)) = C.cut.component (C.leftRim i) := by
  have h := C.cut.component_eq_rot (.inl (C.incoming i))
  simpa only [C.cutRot_incoming] using h.symm

private theorem sameCycle_cut_of_firstReturn {a b : C.CutDarts}
    (h : C.firstReturn.SameCycle (C.retractDart a) (C.retractDart b)) :
    C.cut.rot.SameCycle a b := by
  exact (C.retractDart_sameCycle a).symm.trans
    ((SameCycle.map_of_forall_sameCycle_apply C.firstReturn_step h).trans (C.retractDart_sameCycle b))

theorem cut_sameVertex_offCycle (a b : C.CutDarts)
    (same : C.originalTail a = C.originalTail b)
    (outside : C.originalTail a ∉ Set.range (M.tail ∘ C.forward)) :
    C.cut.tail a = C.cut.tail b := by
  let v := C.originalTail a
  let a' : {d // M.tail d = v} := ⟨C.retractDart a, rfl⟩
  let b' : {d // M.tail d = v} := ⟨C.retractDart b, same.symm⟩
  have hb : (C.newStar v).SameCycle a' b' := by
    rw [C.newStar_eq_of_offCycle outside]
    exact sameCycle_subtypePerm.mpr (M.tail_eq_iff.mp same)
  exact C.cut.tail_eq_iff.mpr (C.sameCycle_cut_of_firstReturn (sameCycle_subtypePerm.mp hb))

theorem cut_vertex_onCycle [Fintype D] (hM : M.Sphere) (i : I) (a : C.CutDarts)
    (hat : C.originalTail a = M.tail (C.forward i)) :
    C.cut.tail a = C.cut.tail (.inl (C.forward i)) ∨
      C.cut.tail a = C.cut.tail (.inl (C.incoming i)) := by
  let v := M.tail (C.forward i)
  let p := C.newStar v
  let first : {d // M.tail d = v} := ⟨C.forward i, rfl⟩
  let second : {d // M.tail d = v} := ⟨C.incoming i, C.tail_incoming i⟩
  let original : {d // M.tail d = v} := ⟨C.retractDart a, hat⟩
  let q (d : {d // M.tail d = v}) : Quotient (SameCycle.setoid p) := Quotient.mk'' d
  have distinct : q first ≠ q second := by
    intro he
    have he' : p.SameCycle first second := Quotient.exact he
    have same : C.firstReturn.SameCycle (C.forward i) (C.incoming i) :=
      sameCycle_subtypePerm.mp he'
    have ht := C.cut.tail_eq_iff.mpr (C.sameCycle_cut_of_firstReturn (a := .inl (C.forward i))
      (b := .inl (C.incoming i)) same)
    have hc := C.cut.same_component_of_sameVertex ht
    rw [C.cut_component_forward, C.cut_component_incoming] at hc
    exact C.cut_separates hM i i hc.symm
  have univ : ({q first, q second} : Finset (Quotient (SameCycle.setoid p))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair distinct]
    rw [← Nat.card_eq_fintype_card, ← orbitCount_def]
    exact (C.newStar_count_of_onCycle i).symm
  have mem : q original ∈ ({q first, q second} : Finset (Quotient (SameCycle.setoid p))) :=
    univ.symm ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with h | h
  · have hs : p.SameCycle original first := Quotient.exact h
    exact Or.inl (C.cut.tail_eq_iff.mpr (C.sameCycle_cut_of_firstReturn
      (sameCycle_subtypePerm.mp hs)))
  · have hs : p.SameCycle original second := Quotient.exact h
    exact Or.inr (C.cut.tail_eq_iff.mpr (C.sameCycle_cut_of_firstReturn
      (sameCycle_subtypePerm.mp hs)))

/-- No two vertices of a cut component project to the same original vertex. -/
theorem cut_sameVertex [Fintype D] (hM : M.Sphere) {a b : C.CutDarts}
    (same : C.originalTail a = C.originalTail b) (hc : C.cut.component a = C.cut.component b) :
    C.cut.tail a = C.cut.tail b := by
  by_cases h : C.originalTail a ∈ Set.range (M.tail ∘ C.forward)
  · obtain ⟨i, hi⟩ := h
    rcases C.cut_vertex_onCycle hM i a hi.symm with ha | ha <;>
      rcases C.cut_vertex_onCycle hM i b (same.symm.trans hi.symm) with hb | hb
    · exact ha.trans hb.symm
    · have h' := (C.cut.same_component_of_sameVertex ha).symm.trans
        (hc.trans (C.cut.same_component_of_sameVertex hb))
      rw [C.cut_component_forward, C.cut_component_incoming] at h'
      exact (C.cut_separates hM i i h'.symm).elim
    · have h' := (C.cut.same_component_of_sameVertex ha).symm.trans
        (hc.trans (C.cut.same_component_of_sameVertex hb))
      rw [C.cut_component_forward, C.cut_component_incoming] at h'
      exact (C.cut_separates hM i i h').elim
    · exact ha.trans hb.symm
  · exact C.cut_sameVertex_offCycle a b same h

/-- Identify each doubled rim dart with the oriented edge it duplicates. -/
def originalDart : C.CutDarts → D
  | .inl d => d
  | .inr (.inl i) => C.forward i
  | .inr (.inr i) => M.rev (C.forward i)

theorem tail_originalDart (d : C.CutDarts) : M.tail (C.originalDart d) = C.originalTail d := by
  rcases d with d | (i | i)
  · rfl
  · exact (C.tail_incoming i).symm
  · exact C.path i

theorem cut_component_reverse (i : I) :
    C.cut.component (.inl (M.rev (C.forward i))) = C.cut.component (C.leftRim i) := by
  simpa only [incoming, Equiv.symm_apply_apply] using C.cut_component_incoming (C.next i) |>.trans
    (C.cut.same_component_of_sameFace (C.leftRim_sameFace (C.next i) i))

theorem originalDart_rev (d : C.CutDarts) : C.originalDart (C.cut.rev d) = M.rev (C.originalDart d) := by
  rcases d with d | (i | i)
  · change C.originalDart (C.cutRev (.inl d)) = M.rev d
    by_cases hf : d ∈ Set.range C.forward
    · obtain ⟨i, rfl⟩ := hf
      rw [C.cutRev_forward]
      rfl
    · by_cases hr : M.rev d ∈ Set.range C.forward
      · obtain ⟨i, hi⟩ := hr
        have hd : d = M.rev (C.forward i) := by rw [hi, M.rev_invol]
        rw [hd, C.cutRev_reverse, M.rev_invol]
        rfl
      · rw [C.cutRev_other hf hr]
        rfl
  · change C.originalDart (C.cutRev (C.leftRim i)) = M.rev (C.forward i)
    rw [C.cutRev_left]
    rfl
  · change C.originalDart (C.cutRev (C.rightRim i)) = M.rev (M.rev (C.forward i))
    rw [C.cutRev_right, M.rev_invol]
    rfl

/-- Each cut component contains at most one copy of any original dart. -/
theorem originalDart_injective_onComponent [Fintype D] (hM : M.Sphere) {a b : C.CutDarts}
    (hc : C.cut.component a = C.cut.component b) (he : C.originalDart a = C.originalDart b) :
    a = b := by
  rcases a with a | (i | i) <;> rcases b with b | (j | j)
  · exact congrArg Sum.inl he
  · change a = C.forward j at he
    subst a
    rw [C.cut_component_forward] at hc
    exact (C.cut_separates hM j j hc.symm).elim
  · change a = M.rev (C.forward j) at he
    subst a
    rw [C.cut_component_reverse] at hc
    exact (C.cut_separates hM j j hc).elim
  · change C.forward i = b at he
    subst b
    rw [C.cut_component_forward] at hc
    exact (C.cut_separates hM i i hc).elim
  · exact congrArg C.leftRim (C.forward.injective he)
  · exact (C.noReverse i j he).elim
  · change M.rev (C.forward i) = b at he
    subst b
    rw [C.cut_component_reverse] at hc
    exact (C.cut_separates hM i i hc.symm).elim
  · exact (C.noReverse j i he.symm).elim
  · exact congrArg C.rightRim (C.forward.injective (M.rev.injective he))

end Cycle

end FiveMinus.PlaneMap.RotationSystem
