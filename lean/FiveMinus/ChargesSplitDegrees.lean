module

public import FiveMinus.ChargesRepresentatives
public import FiveMinus.ChargesSplitAccounting

@[expose] public section

/-! Degree and contact consequences of a minimal zero identification. -/

set_option autoImplicit false

noncomputable section
namespace FiveMinus.Discharge.SupportedGraph

open Finset
open scoped Classical

variable {V : Type*} {G H : SupportedGraph V} {a v b : V}

def interior (G : SupportedGraph V) (rim : Finset V) : Finset V := G.live \ rim

def rimContacts (G : SupportedGraph V) (rim : Finset V) (x : V) : ℕ :=
  (G.test.neighbors x ∩ rim).card

theorem only_interior {rim : Finset V} (h : (H.interior rim).card = 1)
    (hb : b ∈ H.live) (hbRim : b ∉ rim) {x : V} (hx : x ∈ H.live) (hxRim : x ∉ rim) : x = b := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
  have h₁ : b ∈ H.interior rim := Finset.mem_sdiff.mpr ⟨hb, hbRim⟩
  have h₂ : x ∈ H.interior rim := Finset.mem_sdiff.mpr ⟨hx, hxRim⟩
  rw [hy] at h₁ h₂
  exact (Finset.mem_singleton.mp h₂).trans (Finset.mem_singleton.mp h₁).symm

theorem identified_rim_neighbors {rim : Finset V} (h : (H.interior rim).card = 1)
    (hb : b ∈ H.live) (hbRim : b ∉ rim) : H.test.neighbors b ⊆ rim := by
  intro y hy
  obtain ⟨hyl, he⟩ := (NamedTest.mem_neighbors _ _ _).mp hy
  by_contra hnot
  have eq := H.only_interior h hb hbRim hyl hnot
  exact H.graph.irrefl (eq ▸ he)

theorem representative_rim_counts {rim : Finset V}
    (hH : H.Below (G.merge v a b)) (neighborsRim : H.test.neighbors b ⊆ rim)
    (degree : 5 ≤ (H.test.neighbors b).card)
    (onlyA : ∃ y, H.graph.Adj b y ∧ ¬ G.graph.Adj b y)
    (onlyB : ∃ y, H.graph.Adj b y ∧ ¬ G.graph.Adj a y) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 5 ≤ c + d ∧ c ≤ G.rimContacts rim a ∧ d ≤ G.rimContacts rim b := by
  let A := (H.test.neighbors b).filter fun y => ¬ G.graph.Adj b y
  let B := (H.test.neighbors b).filter fun y => G.graph.Adj b y
  refine ⟨A.card, B.card, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hb⟩ := onlyA
    exact Finset.one_le_card.mpr ⟨y, Finset.mem_filter.mpr
      ⟨(NamedTest.mem_neighbors _ _ _).mpr ⟨H.supported hy.symm, hy⟩, hb⟩⟩
  · obtain ⟨y, hy, ha⟩ := onlyB
    have hb := (retained_edge_of_merge_end hH hy).resolve_left ha
    exact Finset.one_le_card.mpr ⟨y, Finset.mem_filter.mpr
      ⟨(NamedTest.mem_neighbors _ _ _).mpr ⟨H.supported hy.symm, hy⟩, hb⟩⟩
  · have h := Finset.card_filter_add_card_filter_not
      (s := H.test.neighbors b) (p := G.graph.Adj b)
    change B.card + A.card = (H.test.neighbors b).card at h
    omega
  · apply Finset.card_le_card
    intro y hy
    obtain ⟨hN, hb⟩ := Finset.mem_filter.mp hy
    have ha := (retained_edge_of_merge_end hH ((NamedTest.mem_neighbors _ _ _).mp hN).2).resolve_right hb
    exact Finset.mem_inter.mpr ⟨(NamedTest.mem_neighbors _ _ _).mpr ⟨G.supported ha.symm, ha⟩,
      neighborsRim hN⟩
  · apply Finset.card_le_card
    intro y hy
    obtain ⟨hN, hb⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_inter.mpr ⟨(NamedTest.mem_neighbors _ _ _).mpr ⟨G.supported hb.symm, hb⟩,
      neighborsRim hN⟩

/-- The one-vertex identified disc supplies at least five spokes from the
two original ends, with at least one supplied by either end. -/
theorem singleton_identified_spokes {rim : Finset V}
    (hH : H.Below (G.merge v a b)) (order : (H.interior rim).card = 1)
    (hb : b ∈ H.live) (hbRim : b ∉ rim) (degree : 5 ≤ (H.test.neighbors b).card)
    (onlyA : ∃ y, H.graph.Adj b y ∧ ¬ G.graph.Adj b y)
    (onlyB : ∃ y, H.graph.Adj b y ∧ ¬ G.graph.Adj a y) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 5 ≤ c + d ∧ c ≤ G.rimContacts rim a ∧ d ≤ G.rimContacts rim b :=
  representative_rim_counts hH (identified_rim_neighbors order hb hbRim) degree onlyA onlyB

theorem degree_eq_three_add_contacts {rim : Finset V} {x : V}
    (hav : a ≠ v) (hab : a ≠ b) (hvb : v ≠ b)
    (neighbors : G.test.neighbors x \ rim = {a, v, b}) :
    (G.test.neighbors x).card = 3 + G.rimContacts rim x := by
  have he : (G.test.neighbors x \ rim).card + (G.test.neighbors x ∩ rim).card =
      (G.test.neighbors x).card := by
    have heq : G.test.neighbors x \ (G.test.neighbors x ∩ rim) = G.test.neighbors x \ rim := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← heq]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  rw [neighbors, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] at he
  · exact he.symm
  · simp [hvb]
  · simp [hav, hab]

end FiveMinus.Discharge.SupportedGraph
