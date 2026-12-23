module

public import FiveMinus.FlatCompose
public import FiveMinus.FlatIndicators
public import FiveMinus.StarGlueCritical
public import FiveMinus.StarGlueNoncrossing
public import FiveMinus.Annulus
public import FiveMinus.FlatPatchMap
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-! Apply the flat certificate to an exposed hole in a concrete critical piece. -/

noncomputable section
namespace FiveMinus
open Finset SimpleGraph
open scoped Classical

universe u
variable {k l : ℕ} {H : SimpleGraph (Fin k)} {V W : Type u} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {o : Outside H W} {d : Decomposition G o l}
variable {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {hs : d.original = ordinary s}
variable {p : Piece s}

/-- An exposed double-wheel hole in a critical piece. The exterior's labels may repeat,
while the ten interior names are exactly the vertices removed from the piece. -/
structure FlatHole (o : Outside H W) (p : Piece s) where
  kept : Piece p.edges
  keepsRim : ∀ ⦃i j⦄, H.Adj i j → (components kept.edges).Adj (Sum.inl i) (Sum.inl j)
  exterior : RimExterior k (cycleGraph 14) (Fin k ⊕ Fin kept.order)
  outside_eq : exterior.outside = kept.fill
  number : Fin kept.order ⊕ Fin 10 ≃ Fin p.order
  edges_eq : pairs (Sum.map id number) (exterior.composeInsertion Certificate.patchInsertion).neqs = p.edges
  annulus : exterior.Annulus.{u}
  backing : Backing o.G o.b
  rimInj : Function.Injective o.b
  edgeRoom : kept.edges.card + 14 ≤ p.edges.card

namespace FlatHole

variable (F : FlatHole o p)

theorem outside_rim : F.exterior.outside.rim = Sum.inl := by rw [F.outside_eq]; rfl

theorem outside_eqs : F.exterior.outside.eqs = ∅ := by rw [F.outside_eq]; rfl

theorem outside_neqs : F.exterior.outside.neqs = F.kept.edges := by rw [F.outside_eq]; rfl

private theorem exteriorGraph_eq :
    F.exterior.flatExteriorGraph o = o.G.map Sum.inl ⊔ (components F.exterior.outside.neqs).map o.joinMap := by
  ext x y
  constructor
  · intro h
    have hm := h.1
    simp only [Sym2.toRel_prop, Finset.mem_coe, mem_union] at hm
    rcases hm with hg | he
    · obtain ⟨hn, a, b, hab, hax, hby⟩ := pairs_map_adj _ hg h.ne
      exact Or.inl ⟨hn, a, b, mem_edgeFinset.mp hab.1, hax, hby⟩
    · exact Or.inr (pairs_map_adj _ he h.ne)
  · rintro (⟨hn, a, b, hab, rfl, rfl⟩ | ⟨hn, a, b, hab, rfl, rfl⟩)
    · refine ⟨?_, hn⟩
      simp only [Sym2.toRel_prop, Finset.mem_coe, mem_union]
      exact .inl ((mem_pairs _ _ _).mpr ⟨s(a,b), mem_edgeFinset.mpr hab, rfl⟩)
    · refine ⟨?_, hn⟩
      simp only [Sym2.toRel_prop, Finset.mem_coe, mem_union]
      exact .inr ((mem_pairs _ _ _).mpr ⟨s(a,b), hab.1, rfl⟩)

@[no_expose] def frame : Book.Frame.{u} (F.exterior.flatExteriorGraph o) (F.exterior.flatBoundary o) :=
  F.exteriorGraph_eq.symm ▸ (F.annulus.back o F.backing F.rimInj).frame

theorem cross (t : Certificate.Test) (h : t.valid = true) :
    (F.exterior.composeInsertion t.insertion).fill.NoCrossing :=
  F.exterior.composeInsertion_noCrossing F.outside_rim F.outside_eqs
    (F.annulus.forest F.outside_rim) t.insertion (t.insertion_noncrossing h)

theorem order_eq : F.kept.order + 10 = p.order := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr F.number

theorem target_vector :
    F.exterior.glue H (Certificate.patchInsertion.fill.projectedVector (cycleGraph 14)) =
      p.fill.projectedVector H := by
  rw [Certificate.patchInsertion.fill.projectedVector_eq_word _
    Certificate.patchInsertion_noncrossing Certificate.patchInsertion_fits,
    F.exterior.glue_word_insertion H _ F.outside_rim]
  let E := (Equiv.refl (Fin k)).sumCongr F.number
  rw [← Filling.projectedVector_relabel _ E H]
  have h : (F.exterior.composeInsertion Certificate.patchInsertion).eqs = ∅ := by
    simp [RimExterior.composeInsertion, RimExterior.compose, F.outside_eqs, Certificate.patchInsertion, pairs]
  have he : (F.exterior.composeInsertion Certificate.patchInsertion).fill.relabel E = p.fill := by
    have heqs : pairs E (F.exterior.composeInsertion Certificate.patchInsertion).eqs = ∅ := by
      rw [h]
      simp [pairs]
    have hrim : (E : Fin k ⊕ (Fin F.kept.order ⊕ Fin 10) → _) ∘ Sum.inl = Sum.inl := rfl
    have hneq := F.edges_eq
    change pairs E (F.exterior.composeInsertion Certificate.patchInsertion).neqs = p.edges at hneq
    unfold Filling.relabel Insert.fill Piece.fill ordinary
    rw [heqs, hrim, hneq]
    rfl
  rw [he]

def functional (w : d.Witness s hs p) : StrongDual ℝ (RimIndex (cycleGraph 14) → ℝ) :=
  w.f.comp (F.exterior.glue H)

theorem functional_unit_pos (w : d.Witness s hs p) :
    0 < F.functional w (Pi.single (discrete (cycleGraph 14)) 1) := by
  change 0 < w.f (F.exterior.glue H (Pi.single (discrete (cycleGraph 14)) 1))
  rw [F.exterior.glue_unit, F.outside_eq, F.kept.fill.projectedVector_eq_word H
    (F.kept.noCrossing (p.noCrossing (d.cross s hs)))
    (F.kept.fits (p.fits (d.size s hs)))]
  have h := w.positive F.kept (.inl (by have := F.order_eq; omega)) F.keepsRim
  exact h

theorem functional_patch_zero (w : d.Witness s hs p) :
    F.functional w (Certificate.patchInsertion.fill.projectedVector (cycleGraph 14)) = 0 := by
  change w.f (F.exterior.glue H _) = 0
  rw [F.target_vector, p.fill.projectedVector_eq_word H
    (p.noCrossing (d.cross s hs)) (p.fits (d.size s hs))]
  exact w.vanishes

theorem functional_test_nonneg (w : d.Witness s hs p) (closed : ContractionClosed.{u})
    (size : Fintype.card W + p.order ≤ Fintype.card V)
    (t : Certificate.Test) (ht : t.valid = true) :
    0 ≤ F.functional w (Certificate.testColumn (cycleGraph 14) t) := by
  have hpFit := p.fits (d.size s hs)
  have hv := hpFit.vertices
  have ho := F.order_eq
  rw [show Nat.card (Fin k ⊕ Fin p.order) = k + p.order by simp] at hv
  have hfit := F.exterior.flatCompose_fits (l := l) t
    (by have := t.order_le; omega)
    (by
      rw [F.outside_neqs]
      have he := F.edgeRoom
      have hpec := hpFit.edges
      change p.edges.card ≤ 3 * l at hpec
      have h₀ := t.neqs_card_of_valid ht
      omega)
  have hsize : Fintype.card W + (F.kept.order + t.order) < Fintype.card V := by
    have := t.order_le
    omega
  let R := F.exterior.flatReplacement o F.outside_eqs t ht F.frame closed (F.cross t ht) hfit hsize
  have he := F.exterior.flatReplacement_vector o F.outside_eqs t ht F.frame closed
    (F.cross t ht) hfit hsize F.outside_rim
  unfold Certificate.testColumn
  rw [map_smul, smul_eq_mul]
  apply mul_nonneg (Nat.cast_nonneg _)
  change 0 ≤ w.f (F.exterior.glue H (t.insertion.fill.projectedVector (cycleGraph 14)))
  rw [← he]
  exact w.lower R

theorem functional_basis_nonneg (w : d.Witness s hs p) (closed : ContractionClosed.{u})
    (size : Fintype.card W + p.order ≤ Fintype.card V) (i : RimIndex (cycleGraph 14)) :
    0 ≤ F.functional w (Pi.single i 1) := by
  simpa only [Certificate.basisTest_column] using
    F.functional_test_nonneg w closed size (Certificate.basisTest i) (Certificate.basisTest_valid i)

theorem functional_basis_le_unit (w : d.Witness s hs p) (closed : ContractionClosed.{u})
    (size : Fintype.card W + p.order ≤ Fintype.card V) (i : RimIndex (cycleGraph 14)) :
    F.functional w (Pi.single i 1) ≤ F.functional w (Pi.single (discrete (cycleGraph 14)) 1) := by
  have hsum (ts : List Certificate.Test) (ht : ∀ t ∈ ts, t.valid = true) :
      0 ≤ F.functional w (ts.map (Certificate.testColumn (cycleGraph 14))).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simpa only [List.map_cons, List.sum_cons, map_add] using
        add_nonneg (F.functional_test_nonneg w closed size t (ht t (.head _)))
          (ih (fun a ha => ht a (.tail _ ha)))
  have he := hsum (Certificate.complementTests i) (Certificate.complementTests_valid i)
  rw [Certificate.complementTests_column, map_sub] at he
  exact sub_nonneg.mp he

include F in
/-- A concrete critical witness excludes the wheel once the checked rows and the
geometric data of its hole are supplied. -/
theorem excluded_of_rows (w : d.Witness s hs p) (closed : ContractionClosed.{u})
    (size : Fintype.card W + p.order ≤ Fintype.card V)
    {ts : List Certificate.Test} (ht : ∀ t ∈ ts, t.valid = true)
    (rs : List (RimIndex (cycleGraph 14) × ℤ)) {scale base : ℤ}
    (hscl : 0 < scale) (hb : 0 < base - (rs.map fun r => max 0 (-r.2)).sum)
    (hrows : ∀ c : Certificate.Pattern, (∃ i : RimIndex (cycleGraph 14), Setoid.ker c = i.val.val) →
      (scale : ℝ) * readRim (cycleGraph 14) c
        (Certificate.patchInsertion.fill.projectedVector (cycleGraph 14)) =
      (((ts.map fun t => t.eval c).sum + base + (rs.map (Certificate.signedIndicator c)).sum : ℤ) : ℝ)) :
    False := by
  have hcol := Certificate.column_identity _ ht rs scale base hrows
  have hpos := Certificate.positive_of_column_identity (F.functional w) hcol hscl hb
    (F.functional_unit_pos w) (fun t h => F.functional_test_nonneg w closed size t (ht t h))
    (F.functional_basis_nonneg w closed size) (F.functional_basis_le_unit w closed size)
  rw [F.functional_patch_zero w] at hpos
  exact (lt_irrefl 0) hpos

end FlatHole
end FiveMinus
