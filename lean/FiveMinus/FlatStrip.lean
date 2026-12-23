module

public import FiveMinus.FlatSite
public import FiveMinus.FlatCollar

@[expose] public section

/-! Read the retained face by skipping consecutive removed spokes at each contact. -/

noncomputable section
namespace FiveMinus.PlaneMap.RotationSystem
open Equiv Equiv.Perm TauCeti SimpleGraph Certificate Finset
open scoped Classical
universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} {P : M.Disc}

namespace Retained

variable (S : M.Retained)

private def splitDart : S.Dart ⊕ {d : D // d ∉ S.darts} ≃ D := Equiv.sumCompl (· ∈ S.darts)

private def splitRotation : Perm (S.Dart ⊕ {d : D // d ∉ S.darts}) :=
  S.splitDart.symm.permCongr M.rot

private theorem splitRotation_pow (d : S.Dart) (n : ℕ) :
    S.splitDart ((S.splitRotation ^ n) (.inl d)) = (M.rot ^ n) d.val := by
  induction n with
  | zero => simp only [pow_zero, one_apply]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have he (x) : S.splitDart (S.splitRotation x) = M.rot (S.splitDart x) := by
      simp only [splitRotation, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [he, ih]

private theorem isLeft_retained (d : S.Dart ⊕ {d : D // d ∉ S.darts}) :
    d.isLeft = true ↔ S.splitDart d ∈ S.darts := by
  cases d with
  | inl d => change true = true ↔ d.val ∈ S.darts; simp [d.property]
  | inr d => change false = true ↔ d.val ∈ S.darts; simp [d.property]

/-- The first retained outgoing dart follows all intermediate removed spokes. -/
theorem rot_val_of_skip (d : S.Dart) {n : ℕ} (hn : 0 < n)
    (hskip : ∀ m, 0 < m → m < n → (M.rot ^ m) d.val ∉ S.darts)
    (hret : (M.rot ^ n) d.val ∈ S.darts) :
    (S.map.rot d).val = (M.rot ^ n) d.val := by
  let σ := S.splitRotation
  let k := σ.returnTimeInl d
  have hk (m : ℕ) : ((σ ^ m) (.inl d)).isLeft = true ↔ (M.rot ^ m) d.val ∈ S.darts := by
    rw [S.isLeft_retained, S.splitRotation_pow]
  have hkn : k = n := by
    apply le_antisymm (σ.returnTimeInl_le hn ((hk n).mpr hret))
    by_contra h
    exact hskip k (σ.returnTimeInl_pos d) (lt_of_not_ge h)
      ((hk k).mp (σ.isLeft_pow_returnTimeInl_apply d))
  have hfirst := congrArg S.splitDart (σ.inl_firstReturnInl_apply d)
  change (S.map.rot d).val = S.splitDart ((σ ^ k) (.inl d)) at hfirst
  rw [hfirst, hkn, S.splitRotation_pow]

end Retained

namespace FlatSite

variable (S : FlatSite P)

/-- Each exterior dart is followed by the outgoing wheel spokes in its corner before
the next exterior dart. -/
structure BoundaryStrip where
  dart : Fin 14 ↪ S.retained.Dart
  skip : ∀ i, ∃ n > 0,
    (∀ m, 0 < m → m < n → (M.rot ^ m) (M.rev (dart i).val) ∉ S.retained.darts) ∧
    (M.rot ^ n) (M.rev (dart i).val) = (dart (i + 1)).val
  interior : M.face (dart 0).val ≠ P.outside
  internal : ∀ i j, M.underlyingGraph.Adj (S.core i) (S.core j) ↔
    (i,j) ∈ patchEdges ∨ (j,i) ∈ patchEdges
  external : ∀ (i : Fin 10) x, x ∉ Set.range S.core → (M.underlyingGraph.Adj (S.core i) x ↔
    ∃ j ∈ decodeSpokes patchContacts[i.val]!, M.tail (dart j.rev).val = x)

namespace BoundaryStrip
variable {S} (B : S.BoundaryStrip)

theorem next (i : Fin 14) : S.retained.map.facePerm (B.dart i) = B.dart (i + 1) := by
  obtain ⟨n, hn, hs, he⟩ := B.skip i
  apply Subtype.ext
  change (S.retained.map.rot (S.retained.map.rev (B.dart i))).val = _
  rw [S.retained.rot_val_of_skip (S.retained.map.rev (B.dart i)) hn hs]
  · exact he
  · exact he.symm ▸ (B.dart (i+1)).property

private theorem exterior_dart_retained {d : D} (hd : M.face d = P.outside) : d ∈ S.retained.darts := by
  have hm (x : D) (hx : M.face x = P.outside) : M.tail x ∈ P.rim := by
    unfold RotationSystem.Disc.rim
    exact Finset.mem_image.mpr ⟨⟨x,hx⟩, Finset.mem_univ _, rfl⟩
  refine ⟨fun ⟨i, hi⟩ => S.off i (hi.symm ▸ hm d hd), fun ⟨i, hi⟩ => S.off i ?_⟩
  have he := hm (M.facePerm d) ((M.face_facePerm d).trans hd)
  rwa [M.tail_facePerm, ← hi] at he

private theorem exterior_step {d : S.retained.Dart} (hd : M.face d.val = P.outside) :
    M.face (S.retained.map.facePerm d).val = P.outside := by
  have he := (M.face_facePerm d.val).trans hd
  rw [S.retained.facePerm_val_of_retained d (exterior_dart_retained he)]
  exact he

private theorem exterior_reaches {d e : S.retained.Dart} (hd : M.face d.val = P.outside)
    (he : S.retained.map.face d = S.retained.map.face e) : M.face e.val = P.outside := by
  obtain ⟨n,rfl⟩ := (S.retained.map.face_eq_iff.mp he).exists_nat_pow_eq
  clear he
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact exterior_step ih

private theorem dart_iterate (n : ℕ) :
    (S.retained.map.facePerm ^ n) (B.dart 0) = B.dart (Fin.ofNat 14 n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, B.next, Fin.ofNat_add]
    rfl

private theorem face_eq (i : Fin 14) :
    S.retained.map.face (B.dart i) = S.retained.map.face (B.dart 0) := by
  symm
  apply S.retained.map.face_eq_iff.mpr
  exact ⟨(i.val : ℤ), by simpa only [zpow_natCast, Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using B.dart_iterate i.val⟩

private def numbering :
    Fin 14 ≃ {d // S.retained.map.face d = S.retained.map.face (B.dart 0)} := by
  let g i := (⟨B.dart i, B.face_eq i⟩ : {d // S.retained.map.face d = S.retained.map.face (B.dart 0)})
  refine Equiv.ofBijective g ⟨fun a b e => B.dart.injective (congrArg Subtype.val e), ?_⟩
  intro d
  obtain ⟨n, hn⟩ := (S.retained.map.face_eq_iff.mp d.property.symm).exists_nat_pow_eq
  exact ⟨Fin.ofNat 14 n, Subtype.ext ((B.dart_iterate n).symm.trans hn)⟩

/-- The skipped sequence is the complete retained face, with its prescribed contact order. -/
@[no_expose] def exposure : S.Exposure where
  f := S.retained.map.face (B.dart 0)
  r := B.numbering
  next := B.next
  dis := fun _ hd he => B.interior (exterior_reaches hd he)
  internal := B.internal
  external := B.external

end BoundaryStrip
end FlatSite
end FiveMinus.PlaneMap.RotationSystem
