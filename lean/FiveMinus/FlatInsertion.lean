module

public import FiveMinus.FlatDrawingCertificate
public import FiveMinus.StarGlue

@[expose] public section

/-! The equality and inequality filling underlying a checked flat test. -/

noncomputable section
namespace FiveMinus.Certificate
open Finset SimpleGraph
open scoped Classical

def Test.order (t : Test) : ℕ := if t.spokes.isEmpty then 0 else 1

theorem Test.order_le (t : Test) : t.order ≤ 1 := by unfold order; split <;> omega

private instance (t : Test) : Subsingleton (Fin t.order) :=
  ⟨fun i j => Fin.ext (by have := t.order_le; omega)⟩

variable (t : Test)

def Chord.pair {U : Type*} (c : Chord) : Sym2 (Rim ⊕ U) :=
  s(Sum.inl c.left, Sum.inl c.right)

def Test.insertion : Insert 14 (Fin t.order) where
  eqs := ((t.chords.filter fun c => c.equal).map Chord.pair).toFinset
  neqs := ((t.chords.filter fun c => !c.equal).map Chord.pair).toFinset ∪
    (t.spokes.toFinset ×ˢ (univ : Finset (Fin t.order))).image
      (fun ij => s(Sum.inl ij.1, Sum.inr ij.2))

@[simp] theorem Test.mem_insertion_eqs {e : Sym2 (Rim ⊕ Fin t.order)} :
    e ∈ t.insertion.eqs ↔ ∃ c ∈ t.chords, c.equal = true ∧ c.pair = e := by
  simp only [insertion, List.mem_toFinset, List.mem_map, List.mem_filter]
  tauto

@[simp] theorem Test.mem_insertion_neqs {e : Sym2 (Rim ⊕ Fin t.order)} :
    e ∈ t.insertion.neqs ↔ (∃ c ∈ t.chords, c.equal = false ∧ c.pair = e) ∨
      ∃ i ∈ t.spokes, ∃ j : Fin t.order, s(Sum.inl i, Sum.inr j) = e := by
  simp only [insertion, mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    Bool.not_eq_true', mem_image, Prod.exists, mem_product, mem_univ, and_true]
  constructor
  · rintro (⟨c, ⟨hc, he⟩, hce⟩ | ⟨i, j, hi, hje⟩)
    · exact .inl ⟨c, hc, he, hce⟩
    · exact .inr ⟨i, hi, j, hje⟩
  · rintro (⟨c, hc, he, hce⟩ | ⟨i, hi, j, hje⟩)
    · exact .inl ⟨c, ⟨hc, he⟩, hce⟩
    · exact .inr ⟨i, j, hi, hje⟩

private theorem Test.neqs_card_le :
    t.insertion.neqs.card ≤ t.chords.length + t.spokes.length := by
  unfold insertion
  refine card_union_le _ _ |>.trans (add_le_add ?_ ?_)
  · exact (List.toFinset_card_le _).trans
      (by rw [List.length_map]; exact List.length_filter_le _ _)
  · refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ t.order_le).trans (by simpa using List.toFinset_card_le t.spokes)

theorem Test.neqs_card_of_valid (h : t.valid = true) : t.insertion.neqs.card ≤ 14 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsum := h.1
  exact t.neqs_card_le.trans (by omega)

theorem Test.insertion_fits {l : ℕ} (h : t.valid = true) (hl : 15 ≤ l) : t.insertion.fill.Fits l where
  vertices := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have := t.order_le
    omega
  edges := by
    exact (t.neqs_card_of_valid h).trans (by omega)

private def Test.toOption (W : Type*) : (W ⊕ Fin t.order) ↪ Option W where
  toFun := Sum.elim some (fun _ => none)
  inj' := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Option.some.inj h)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subsingleton.elim i j)

private theorem Test.mem_insertion_total {e : Sym2 (Rim ⊕ Fin t.order)}
    (he : e ∈ t.insertion.eqs ∪ t.insertion.neqs) :
    (∃ c ∈ t.chords, c.pair = e) ∨ ∃ i ∈ t.spokes, ∃ j : Fin t.order, s(Sum.inl i, Sum.inr j) = e := by
  rcases mem_union.mp he with he | he
  · obtain ⟨c, hc, _, hc'⟩ := (t.mem_insertion_eqs).mp he
    exact .inl ⟨c, hc, hc'⟩
  · rcases (t.mem_insertion_neqs).mp he with ⟨c, hc, _, hc'⟩ | hspoke
    · exact .inl ⟨c, hc, hc'⟩
    · exact .inr hspoke

private theorem Test.mapped_components_le {S : Finset (Sym2 (Rim ⊕ Fin t.order))}
    (hS : S ⊆ t.insertion.neqs) :
    components (pairs (t.toOption Rim) (t.insertion.eqs ∪ S)) ≤ t.attachment := by
  intro a b h
  obtain ⟨e, he, hab⟩ := (mem_pairs _ _ _).mp h.1
  rcases t.mem_insertion_total (union_subset_union Subset.rfl hS he) with ⟨c, hc, rfl⟩ | ⟨i, hi, j, rfl⟩
  · change s(some c.left, some c.right) = s(a,b) at hab
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun e => h.ne (congrArg some e), c, hc, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨fun e => h.ne (congrArg some e), c, hc, .inr ⟨rfl, rfl⟩⟩
  · change s(some i, none) = s(a,b) at hab
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact List.mem_toFinset.mpr hi

theorem Test.insertion_noncrossing (h : t.valid = true) : t.insertion.fill.NoCrossing := by
  intro S hS a b c d hab hbc hcd hac hbd
  let H := components (pairs (t.toOption Rim) (t.insertion.eqs ∪ S))
  let p := Test.reachable_partition h (H := H) (t.mapped_components_le (mem_powerset.mp hS))
  have he (a b : Rim) : p.val.r a b ↔ t.insertion.fill.links S a = t.insertion.fill.links S b := by
    change H.Reachable (some a) (some b) ↔ _
    rw [← SimpleGraph.ConnectedComponent.eq]
    have hu : (letI : DecidableEq (Rim ⊕ Fin t.order) := fun a b => Classical.propDecidable (a = b)
        t.insertion.eqs ∪ S) = t.insertion.eqs ∪ S := by
      ext e
      simp only [mem_union]
    simp only [Filling.links, traceMap, Insert.fill, Function.comp_apply]
    rw [hu]
    exact map_link (t.toOption Rim) (t.insertion.eqs ∪ S) (Sum.inl a) (Sum.inl b)
  exact (he a b).mp (p.property hab hbc hcd ((he a c).mpr hac) ((he b d).mpr hbd))

universe u v
variable {W : Type v} [Fintype W] {J : SimpleGraph W} {b : Rim → W}

def Test.joined (t : Test) (J : SimpleGraph W) (b : Rim → W) : SimpleGraph (W ⊕ Fin t.order) :=
  components (pairs Sum.inl J.edgeFinset ∪ pairs (Sum.map b id) (t.insertion.eqs ∪ t.insertion.neqs))

private theorem Test.joined_le (t : Test) :
    t.joined J b ≤
      (withSpokes (J ⊔ t.chordGraph.map b) (b '' (t.spokes.toFinset : Set Rim))).comap (t.toOption W) := by
  intro x y hxy
  have hmem : s(x,y) ∈ pairs Sum.inl J.edgeFinset ∪ pairs (Sum.map b id) (t.insertion.eqs ∪ t.insertion.neqs) :=
    hxy.1
  rcases mem_union.mp hmem with he | he
  · obtain ⟨e, he, hs⟩ := (mem_pairs _ _ _).mp he
    induction e using Sym2.ind with
    | mk a c =>
      have hac : J.Adj a c := mem_edgeFinset.mp he
      change s(Sum.inl a, Sum.inl c) = s(x,y) at hs
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hac
      · exact Or.inl hac.symm
  · obtain ⟨e, he, hs⟩ := (mem_pairs _ _ _).mp he
    rcases t.mem_insertion_total he with ⟨c, hc, rfl⟩ | ⟨i, hi, j, rfl⟩
    · change s(Sum.inl (b c.left), Sum.inl (b c.right)) = s(x,y) at hs
      have hne : c.left ≠ c.right := by
        intro hne
        rw [hne] at hs
        exact hxy.ne ((Sym2.eq_iff.mp hs).elim (fun e => e.1.symm.trans e.2) (fun e => e.2.symm.trans e.1))
      have hadj : t.chordGraph.Adj c.left c.right := ⟨hne, c, hc, .inl ⟨rfl, rfl⟩⟩
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨fun he => hxy.ne (congrArg Sum.inl he), c.left, c.right, hadj, rfl, rfl⟩
      · exact Or.inr ⟨fun he => hxy.ne (congrArg Sum.inl he), c.right, c.left, hadj.symm, rfl, rfl⟩
    · change s(Sum.inl (b i), Sum.inr j) = s(x,y) at hs
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨i, List.mem_toFinset.mpr hi, rfl⟩

private def Test.withoutCentre (t : Test) (ht : t.order = 0) : (W ⊕ Fin t.order) ↪ W where
  toFun := Sum.elim id (fun i => Fin.elim0 (Fin.cast ht i))
  inj' := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl h
    · exact (Fin.cast ht j).elim0
    · exact (Fin.cast ht i).elim0
    · exact (Fin.cast ht i).elim0

theorem Test.joined_planar (t : Test) (h : t.valid = true) (B : Book.Frame.{u} J b)
    (closed : ContractionClosed.{u}) : (t.joined J b).IsPlanar := by
  by_cases hs : t.spokes = []
  · have hzero : t.order = 0 := by simp [order, hs]
    apply ((Test.augment h B closed).comap (t.withoutCentre hzero)).mono
    intro x y hxy
    have hj := t.joined_le hxy
    rcases x with x | x
    · rcases y with y | y
      · exact hj
      · exact (Fin.cast hzero y).elim0
    · exact (Fin.cast hzero x).elim0
  · obtain ⟨i, hi⟩ := t.spokes.exists_mem_of_ne_nil hs
    have hn : t.spokes.toFinset.Nonempty := ⟨i, List.mem_toFinset.mpr hi⟩
    exact ((Test.augment_withSpokes h B closed hn).comap (t.toOption W)).mono t.joined_le

end FiveMinus.Certificate
