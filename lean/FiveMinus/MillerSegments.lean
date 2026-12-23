module

public import FiveMinus.MillerBFS
public import TauCeti.Combinatorics.SimpleGraph.EvenDegree

@[expose] public section

/-! The edges and vertices of a shortest-path segment in a band of levels. -/

namespace FiveMinus.Miller
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {r v : V}

/-- Take the portion of a walk from index `a` through index `b`, truncating
at the end of the walk. -/
def segment (p : G.Walk r v) (a b : ℕ) :
    G.Walk (p.getVert a) ((p.drop a).getVert (b-a)) :=
  (p.drop a).take (b-a)

theorem segment_length_le (p : G.Walk r v) (a b : ℕ) : (segment p a b).length ≤ b-a := by
  rw [segment, Walk.take_length]
  exact min_le_left _ _

theorem segment_end (p : G.Walk r v) {a b : ℕ} (hab : a ≤ b) :
    (p.drop a).getVert (b-a) = p.getVert b := by rw [Walk.drop_getVert, Nat.add_sub_of_le hab]

theorem segment_edge_iff {p : G.Walk r v} {a b : ℕ} (hab : a ≤ b) {e : Sym2 V} :
    e ∈ (segment p a b).edgeSet ↔
      ∃ i, a ≤ i ∧ i < b ∧ i < p.length ∧ s(p.getVert i, p.getVert (i+1)) = e := by
  change e ∈ (segment p a b).edges ↔ _
  rw [segment, Walk.edges_take, Walk.edges_drop]
  constructor
  · intro he
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp he
    rw [List.length_take, List.length_drop, Walk.length_edges] at hi
    have hi' : a + i < p.edges.length := by
      rw [Walk.length_edges]
      omega
    have he' : p.edges[a+i] = e := by simpa only [List.getElem_take, List.getElem_drop] using he
    refine ⟨a+i, by omega, by omega, by omega, ?_⟩
    rwa [Walk.getElem_edges] at he'
  · rintro ⟨i, hai, hib, hil, rfl⟩
    apply List.mem_iff_getElem.mpr
    have hj : i-a < ((p.edges.drop a).take (b-a)).length := by
      rw [List.length_take, List.length_drop, Walk.length_edges]
      omega
    refine ⟨i-a, hj, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, Walk.getElem_edges, Nat.add_sub_of_le hai]

/-- Every edge of a shortest-path segment joins consecutive distance levels,
both in the closed interval used to specify the segment. -/
theorem segment_edge_levels {p : G.Walk r v} (hp : p.length = G.dist r v)
    {a b : ℕ} (hab : a ≤ b) {x y : V} (he : s(x,y) ∈ (segment p a b).edgeSet) :
    (a ≤ G.dist x r ∧ G.dist x r < b ∧ G.dist y r = G.dist x r + 1) ∨
    (a ≤ G.dist y r ∧ G.dist y r < b ∧ G.dist x r = G.dist y r + 1) := by
  obtain ⟨i, hai, hib, hil, heq⟩ := (segment_edge_iff hab).mp he
  have h₁ := geodesic_level hp hil.le
  have h₂ := geodesic_level hp (show i + 1 ≤ p.length from hil)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨by omega, by omega, by omega⟩
  · exact .inr ⟨by omega, by omega, by omega⟩

end FiveMinus.Miller
