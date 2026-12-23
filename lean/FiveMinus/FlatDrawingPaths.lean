module

public import FiveMinus.FlatDrawingCore

@[expose] public section

/-! Disjoint walks in a compatible chord and spoke system have nonalternating ends. -/

namespace FiveMinus
open SimpleGraph
open scoped Classical

private theorem edge_of_side_change {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (side : V → Prop) (h : ¬ (side u ↔ side v)) :
    ∃ a b, G.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support ∧ ¬ (side a ↔ side b) := by
  induction p with
  | nil => exact (h Iff.rfl).elim
  | @cons a b c hab p ih =>
    by_cases he : side a ↔ side b
    · obtain ⟨i, j, hij, hi, hj, hchange⟩ := ih (fun hbc => h (he.trans hbc))
      exact ⟨i, j, hij, .tail a hi, .tail a hj, hchange⟩
    · exact ⟨a, b, hab, Walk.start_mem_support _, .tail a p.start_mem_support, he⟩

variable {k : ℕ} {F : SimpleGraph (Fin k)} {S : Finset (Fin k)}

private def Interleaves (i j u v : Fin k) : Prop :=
  (i < u ∧ u < j ∧ j < v) ∨ (u < i ∧ i < v ∧ v < j)

private theorem Interleaves.symm {i j u v : Fin k} (h : Interleaves i j u v) :
    Interleaves u v i j := Or.symm h

private theorem interleaves_iff {i j u v : Fin k}
    (hij : i < j) (huv : u < v) (hui : u ≠ i) (huj : u ≠ j)
    (hvi : v ≠ i) (hvj : v ≠ j) :
    Interleaves i j u v ↔ ¬ ((i < u ∧ u < j) ↔ (i < v ∧ v < j)) := by
  unfold Interleaves
  omega

private theorem no_interleaves (hc : Chords F) {i j u v : Fin k}
    (hij : F.Adj i j) (huv : F.Adj u v) : ¬ Interleaves i j u v := by
  rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
  · exact hc h₁ h₂ h₃ hij huv
  · exact hc h₁ h₂ h₃ huv hij

private theorem side_same_of_edge (hc : Chords F) {i j u v : Fin k}
    (hij : F.Adj i j) (hij' : i < j) (huv : F.Adj u v)
    (hui : u ≠ i) (huj : u ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) :
    (i < u ∧ u < j) ↔ (i < v ∧ v < j) := by
  by_contra hn
  rcases huv.ne.lt_or_gt with hlt | hgt
  · exact no_interleaves hc hij huv ((interleaves_iff hij' hlt hui huj hvi hvj).mpr hn)
  · exact no_interleaves hc hij huv.symm ((interleaves_iff hij' hgt hvi hvj hui huj).mpr
      (fun h => hn h.symm))

private theorem side_of_spoke (hs : StarCompatible F S) {i j u : Fin k}
    (hij : F.Adj i j) (hu : u ∈ S) (hui : u ≠ i) (huj : u ≠ j) :
    (∃ v ∈ S, i < v ∧ v < j) ↔ (i < u ∧ u < j) := by
  constructor
  · rintro ⟨v, hv, hiv, hvj⟩
    by_contra hn
    exact hs hij hv hu hiv hvj (by omega)
  · exact fun h => ⟨u, hu, h⟩

private theorem no_walk_across_chord (hc : Chords F) (hs : StarCompatible F S)
    {i j u v : Fin k} (hij : F.Adj i j) (hij' : i < j)
    (p : (withSpokes F (S : Set (Fin k))).Walk (some u) (some v))
    (hi : some i ∉ p.support) (hj : some j ∉ p.support)
    (hcross : ¬ ((i < u ∧ u < j) ↔ (i < v ∧ v < j))) : False := by
  let side : Option (Fin k) → Prop
    | none => ∃ v ∈ S, i < v ∧ v < j
    | some v => i < v ∧ v < j
  obtain ⟨a, b, hab, ha, hb, hne⟩ := edge_of_side_change p side hcross
  have hai (a : Fin k) (ha : some a ∈ p.support) : a ≠ i := fun h => hi (h ▸ ha)
  have haj (a : Fin k) (ha : some a ∈ p.support) : a ≠ j := fun h => hj (h ▸ ha)
  apply hne
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact side_of_spoke hs hij hab (hai b hb) (haj b hb)
  | some a =>
    cases b with
    | none => exact (side_of_spoke hs hij hab (hai a ha) (haj a ha)).symm
    | some b => exact side_same_of_edge hc hij hij' hab (hai a ha) (haj a ha) (hai b hb) (haj b hb)

private theorem interleaving_chord_of_walk {i j u v : Fin k}
    (hij : i < j) (p : (withSpokes F (S : Set (Fin k))).Walk (some u) (some v))
    (hnone : none ∉ p.support) (hi : some i ∉ p.support) (hj : some j ∉ p.support)
    (hcross : ¬ ((i < u ∧ u < j) ↔ (i < v ∧ v < j))) :
    ∃ a b, F.Adj a b ∧ a < b ∧ some a ∈ p.support ∧ some b ∈ p.support ∧ Interleaves a b i j := by
  let side : Option (Fin k) → Prop
    | none => False
    | some v => i < v ∧ v < j
  obtain ⟨a, b, hab, ha, hb, hne⟩ := edge_of_side_change p side hcross
  cases a with
  | none => exact (hnone ha).elim
  | some a =>
    cases b with
    | none => exact (hnone hb).elim
    | some b =>
      have hai : a ≠ i := fun h => hi (h ▸ ha)
      have haj : a ≠ j := fun h => hj (h ▸ ha)
      have hbi : b ≠ i := fun h => hi (h ▸ hb)
      have hbj : b ≠ j := fun h => hj (h ▸ hb)
      change F.Adj a b at hab
      rcases hab.ne.lt_or_gt with hlt | hgt
      · exact ⟨a, b, hab, hlt, ha, hb, ((interleaves_iff hij hlt hai haj hbi hbj).mpr hne).symm⟩
      · exact ⟨b, a, hab.symm, hgt, hb, ha, ((interleaves_iff hij hgt hbi hbj hai haj).mpr
          (fun h => hne h.symm)).symm⟩

private theorem no_disjoint_of_interleaves (hc : Chords F) (hs : StarCompatible F S)
    {i j u v : Fin k} (hcross : Interleaves i j u v)
    (p : (withSpokes F (S : Set (Fin k))).Walk (some u) (some v))
    (q : (withSpokes F (S : Set (Fin k))).Walk (some i) (some j))
    (hnone : none ∉ p.support) (hdisj : p.support.Disjoint q.support) : False := by
  have hij : i < j := by unfold Interleaves at hcross; omega
  have huv : u < v := by unfold Interleaves at hcross; omega
  have hui : u ≠ i := by unfold Interleaves at hcross; omega
  have huj : u ≠ j := by unfold Interleaves at hcross; omega
  have hvi : v ≠ i := by unfold Interleaves at hcross; omega
  have hvj : v ≠ j := by unfold Interleaves at hcross; omega
  have hi : some i ∉ p.support := fun h => hdisj h q.start_mem_support
  have hj : some j ∉ p.support := fun h => hdisj h q.end_mem_support
  obtain ⟨a, b, hab, hab', ha, hb, hcross'⟩ := interleaving_chord_of_walk hij p hnone hi hj
    ((interleaves_iff hij huv hui huj hvi hvj).mp hcross)
  apply no_walk_across_chord hc hs hab hab' q (hdisj ha) (hdisj hb)
  unfold Interleaves at hcross'
  omega

/-- Walks between alternating terminals of the chord and star drawing share a vertex. -/
theorem Chords.not_disjoint_alternating (hc : Chords F) (hs : StarCompatible F S)
    {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (p : (withSpokes F (S : Set (Fin k))).Walk (some a) (some c))
    (q : (withSpokes F (S : Set (Fin k))).Walk (some b) (some d)) :
    ¬ p.support.Disjoint q.support := by
  intro hdisj
  by_cases hn : none ∈ p.support
  · exact no_disjoint_of_interleaves hc hs (.inl ⟨hab, hbc, hcd⟩) q p
      (hdisj hn) (fun _ hq hp => hdisj hp hq)
  · exact no_disjoint_of_interleaves hc hs (.inr ⟨hab, hbc, hcd⟩) p q hn hdisj

/-- Any choice of edges from a compatible test induces a noncrossing rim partition. -/
def Chords.reachable_partition (hc : Chords F) (hs : StarCompatible F S)
    {H : SimpleGraph (Option (Fin k))} (hH : H ≤ withSpokes F (S : Set (Fin k))) :
    NoncrossingPartition k :=
  ⟨⟨fun a b => H.Reachable (some a) (some b),
      ⟨fun _ => Reachable.refl _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩, by
    intro a b c d hab hbc hcd hac hbd
    obtain ⟨p⟩ := hac
    obtain ⟨q⟩ := hbd
    by_contra hn
    apply hc.not_disjoint_alternating hs hab hbc hcd (p.mapLe hH) (q.mapLe hH)
    rw [Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support]
    intro x hp hq
    exact hn ((p.reachable_of_mem_support p.start_mem_support hp).trans
      (q.reachable_of_mem_support hq q.start_mem_support))⟩

end FiveMinus
