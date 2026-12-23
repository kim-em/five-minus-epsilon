module

public import FiveMinus.FlatStrip
public import FiveMinus.FlatPortsReference
public import FiveMinus.ChargesFlatMap

@[expose] public section

/-! Recover the outer contact walk from the oriented six-dart core fans. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem.FlatSite
open Equiv.Perm Finset SimpleGraph Certificate Certificate.FlatPatchMap
open scoped Classical
universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

/-- The actual cyclic ports at the ten wheel vertices, with the internal ports identified. -/
structure Ports (S : FlatSite P) where
  simple : M.SimpleEdges
  dart : ∀ i : Fin 10, Fin 6 ≃ {d // M.tail d = S.core i}
  rotate : ∀ i n, M.rot (dart i n).val = (dart i (n+1)).val
  internal : ∀ i n j, portHead i n = .inr j → M.head (dart i n).val = S.core j
  edges : ∀ i j, M.underlyingGraph.Adj (S.core i) (S.core j) ↔
    (i,j) ∈ patchEdges ∨ (j,i) ∈ patchEdges
  triangle : ∀ i d, M.tail d = S.core i → M.perimeter (M.face d) = 3

namespace Ports
variable {S : FlatSite P} (T : S.Ports)

private def arcStartDart (i : Rim) : D := (T.dart (arcCore i) (arcStart i)).val
private def arcEndDart (i : Rim) : D := (T.dart (arcCore i) (arcEnd i)).val

private theorem rotate_arcStart (i : Rim) :
    M.rot (T.arcStartDart i) = T.arcEndDart i :=
  T.rotate _ _

private theorem triangle_return' {a b : D} (h : M.rot a = b) (ht : M.perimeter (M.face b) = 3) :
    M.facePerm (M.facePerm b) = M.rev a := by
  have hr := Discharge.MapNeighbors.FaceCycles.triangle_return M b ht
  change M.rot (M.rev (M.facePerm (M.facePerm b))) = b at hr
  have he := M.rot.injective (hr.trans h.symm)
  have hh := congrArg M.rev he
  rwa [M.rev_invol] at hh

private def rimRaw (i : Rim) : D := M.facePerm (T.arcEndDart i)

private theorem raw_facePerm (i : Rim) : M.facePerm (T.rimRaw i) = M.rev (T.arcStartDart i) :=
  triangle_return' (T.rotate_arcStart i) (T.triangle _ _ (T.dart (arcCore i) (arcEnd i)).property)

private theorem predecessor (i : Rim) :
    T.arcEndDart (i-1) = T.arcStartDart i ∨
      M.rot (M.rev (T.arcStartDart i)) = M.rev (T.arcEndDart (i-1)) := by
  rcases sharedPorts i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · apply Or.inl
    change (T.dart (arcCore (i-1)) (arcEnd (i-1))).val =
      (T.dart (arcCore i) (arcStart i)).val
    rw [h₁, h₂]
  · right
    let a := (T.dart (arcCore (i-1)) (arcEnd (i-1)+1)).val
    let b := (T.dart (arcCore i) (arcStart i-1)).val
    have hab : M.rev a = b := T.simple.unique
      ((T.internal _ _ _ h₁).trans (T.dart (arcCore i) (arcStart i-1)).property.symm)
      ((congrArg M.tail (M.rev_invol a)).trans
        ((T.dart (arcCore (i-1)) (arcEnd (i-1)+1)).property.trans (T.internal _ _ _ h₂).symm))
    have ha : M.rot (T.arcEndDart (i-1)) = a := T.rotate _ _
    have hb : M.facePerm a = T.arcStartDart i := by
      change M.rot (M.rev a) = _
      rw [hab]
      have he := T.rotate (arcCore i) (arcStart i-1)
      simpa [b, arcStartDart] using he
    rw [← hb]
    exact triangle_return' ha (T.triangle _ _ (T.dart (arcCore (i-1)) (arcEnd (i-1)+1)).property)

private def terminal (i : Rim) : M.Vertex := M.head (T.arcStartDart i)

private theorem head_arcEnd (i : Rim) : M.head (T.arcEndDart (i-1)) = T.terminal i := by
  rcases T.predecessor i with he | he
  · exact congrArg M.head he
  · exact (congrArg M.tail he).symm.trans (M.tail_rot (M.rev (T.arcStartDart i)))

private theorem terminal_head (i : Fin 10) (n : Fin 6) (j : Rim) (h : portHead i n = .inl j) :
    M.head (T.dart i n).val = T.terminal j := by
  rcases port_terminal_cases i n j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact T.head_arcEnd j

private theorem external_head {i : Fin 10} {n : Fin 6} {j : Rim} (h : portHead i n = .inl j) :
    M.head (T.dart i n).val ∉ Set.range S.core := by
  rintro ⟨k, hk⟩
  have hadj : M.underlyingGraph.Adj (S.core i) (S.core k) := by
    let d := (T.dart i n).val
    have he : M.tail d = S.core i := (T.dart i n).property
    exact ⟨fun hne => T.simple.noLoop d (he.trans (hne.trans hk)), d, he, hk.symm⟩
  obtain ⟨m, hm⟩ := internal_port i k ((T.edges i k).mp hadj)
  have he := T.simple.unique ((T.dart i n).property.trans (T.dart i m).property.symm)
    (hk.symm.trans (T.internal i m k hm).symm)
  have hnm : n = m := (T.dart i).injective (Subtype.ext he)
  exact Sum.inl_ne_inr (h.symm.trans (hnm.symm ▸ hm))

private theorem terminal_external (i : Rim) : T.terminal i ∉ Set.range S.core :=
  T.external_head (arcPorts i).1

private theorem rimRaw_head (i : Rim) : M.head (T.rimRaw i) = T.terminal i :=
  (M.tail_facePerm (T.rimRaw i)).symm.trans (congrArg M.tail (T.raw_facePerm i))

private theorem rimRaw_tail (i : Rim) : M.tail (T.rimRaw i) = T.terminal (i+1) := by
  rw [rimRaw, M.tail_facePerm]
  simpa only [add_sub_cancel_right] using T.head_arcEnd (i+1)

private theorem rimRaw_retained (i : Rim) : T.rimRaw i ∈ S.retained.darts := by
  refine ⟨?_, ?_⟩
  · rw [T.rimRaw_tail]
    exact T.terminal_external (i+1)
  · rw [T.rimRaw_head]
    exact T.terminal_external i

private theorem rimRaw_injective : Function.Injective T.rimRaw := by
  intro i j h
  have he := congrArg M.facePerm h
  rw [T.raw_facePerm, T.raw_facePerm] at he
  have he' := M.rev.injective he
  have hc : arcCore i = arcCore j := S.core.injective
    (((T.dart (arcCore i) (arcStart i)).property.symm.trans (congrArg M.tail he')).trans
      (T.dart (arcCore j) (arcStart j)).property)
  change (T.dart (arcCore i) (arcStart i)).val = (T.dart (arcCore j) (arcStart j)).val at he'
  rw [hc] at he'
  exact arcStart_injective i j hc ((T.dart (arcCore j)).injective (Subtype.ext he'))

private theorem rimRaw_interior (i : Rim) : M.face (T.rimRaw i) ≠ P.outside := by
  intro h
  have h' : M.face (T.arcEndDart i) = P.outside :=
    (M.face_facePerm (T.arcEndDart i)).symm.trans h
  apply S.off (arcCore i)
  unfold RotationSystem.Disc.rim
  exact mem_image.mpr ⟨⟨T.arcEndDart i,h'⟩, mem_univ _, (T.dart _ _).property⟩

private theorem removed_reversal (i : Fin 10) (n : Fin 6) :
    M.rev (T.dart i n).val ∉ S.retained.darts := by
  intro h
  have hn : M.head (M.rev (T.dart i n).val) ∉ Set.range S.core := h.2
  change M.tail (M.rev (M.rev (T.dart i n).val)) ∉ _ at hn
  rw [M.rev_invol] at hn
  exact hn ⟨i, (T.dart i n).property.symm⟩

private theorem skip_raw (i : Rim) :
    ∃ n > 0,
      (∀ m, 0 < m → m < n → (M.rot ^ m) (M.rev (T.rimRaw i)) ∉ S.retained.darts) ∧
      (M.rot ^ n) (M.rev (T.rimRaw i)) = T.rimRaw (i-1) := by
  have h1 : (M.rot ^ 1) (M.rev (T.rimRaw i)) = M.rev (T.arcStartDart i) := by
    rw [pow_one]
    exact T.raw_facePerm i
  have hrem₁ : (M.rot ^ 1) (M.rev (T.rimRaw i)) ∉ S.retained.darts := by
    rw [h1]
    exact T.removed_reversal (arcCore i) (arcStart i)
  rcases T.predecessor i with he | he
  · refine ⟨2, by decide, ?_, ?_⟩
    · intro m hm hm'
      have : m = 1 := by omega
      rwa [this]
    · rw [show (2 : ℕ) = 1 + 1 by decide, pow_succ', Equiv.Perm.mul_apply, h1, ← he]
      rfl
  · have h2 : (M.rot ^ 2) (M.rev (T.rimRaw i)) = M.rev (T.arcEndDart (i-1)) := by
      rw [show (2 : ℕ) = 1 + 1 by decide, pow_succ', Equiv.Perm.mul_apply, h1, he]
    have hrem₂ : (M.rot ^ 2) (M.rev (T.rimRaw i)) ∉ S.retained.darts := by
      rw [h2]
      exact T.removed_reversal (arcCore (i-1)) (arcEnd (i-1))
    refine ⟨3, by decide, ?_, ?_⟩
    · intro m hm hm'
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · exact hrem₁
      · exact hrem₂
    · rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ', Equiv.Perm.mul_apply, h2]
      rfl

private theorem terminal_dart (i : Rim) :
    M.tail (T.rimRaw (retainedIndex i.rev)) = T.terminal i := by
  rw [T.rimRaw_tail, retainedIndex, Fin.rev_rev, sub_add_cancel]

/-- The fourteen intervals along the exterior of the oriented wheel. -/
@[no_expose] def strip : S.BoundaryStrip where
  dart := ⟨fun i => ⟨T.rimRaw (retainedIndex i), T.rimRaw_retained _⟩,
    by
      intro i j he
      have h := T.rimRaw_injective (congrArg Subtype.val he)
      exact retainedIndex_injective i j h⟩
  skip := by
    intro i
    change ∃ n > 0, (∀ m, 0 < m → m<n → (M.rot ^ m) (M.rev (T.rimRaw (retainedIndex i))) ∉
      S.retained.darts) ∧ (M.rot ^ n) (M.rev (T.rimRaw (retainedIndex i))) = T.rimRaw (retainedIndex (i+1))
    rw [retainedIndex_next]
    exact T.skip_raw (retainedIndex i)
  interior := T.rimRaw_interior _
  internal := T.edges
  external := by
    intro i x hx
    constructor
    · rintro ⟨_,d,hd,he⟩
      obtain ⟨n, hn⟩ := (T.dart i).surjective ⟨d,hd⟩
      have hdn : (T.dart i n).val = d := congrArg Subtype.val hn
      cases hport : portHead i n with
      | inl j =>
        have h' := T.terminal_head i n j hport
        rw [hdn, he] at h'
        exact ⟨j, (contact_port i j).mpr ⟨n,hport⟩, (T.terminal_dart j).trans h'.symm⟩
      | inr k =>
        have h' := T.internal i n k hport
        rw [hdn, he] at h'
        exact (hx ⟨k,h'.symm⟩).elim
    · rintro ⟨j,hj,he⟩
      obtain ⟨n,hn⟩ := (contact_port i j).mp hj
      have h' := (T.terminal_head i n j hn).trans ((T.terminal_dart j).symm.trans he)
      exact ⟨fun h => hx ⟨i,h⟩, (T.dart i n).val, (T.dart i n).property, h'⟩

def exposure : S.Exposure := T.strip.exposure

end Ports
end FiveMinus.PlaneMap.RotationSystem.FlatSite
