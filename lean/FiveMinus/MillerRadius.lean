module

public import FiveMinus.MillerBFS
public import FiveMinus.MillerCycle

@[expose] public section

/-! Weighted cycle separators in the case of bounded radius. -/

namespace FiveMinus.Miller
open SimpleGraph PlaneMap
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] [Nonempty D] (M : RotationSystem D)

/-- The two parts of a cycle cut carry the sums of the original face weights. -/
noncomputable def faceWeight {I : Type*} [Fintype I] (C : M.Cycle I)
    (w : M.Face → ℕ) (component : C.cut.Component) : ℕ :=
  ∑ f ∈ Finset.univ.filter (fun f => C.faceComponent f = component), w f

omit [Nonempty D] in
/-- A simple closed walk with a balanced face partition yields a cut with
balanced component weights. -/
theorem balanced_faceWeight_of_boundary (hm : SimplePrimal M) (hs : M.Sphere)
    {v : M.Vertex} {p : (primal M).Walk v v} (hp : p.IsCycle) {S : Finset M.Face}
    (he : p.edgeSet = (boundary M S).edgeSet) (w : M.Face → ℕ)
    (hS : 3 * (∑ f ∈ S, w f) ≤ 2 * (∑ f, w f) + 1)
    (hSc : 3 * (∑ f ∈ Sᶜ, w f) ≤ 2 * (∑ f, w f) + 1) (i : Fin p.length) :
    let C := cycleOfWalk M p hp
    3 * faceWeight M C w (C.cut.component (C.leftRim i)) ≤ 2 * (∑ f, w f) + 1 ∧
    3 * faceWeight M C w (C.cut.component (C.rightRim i)) ≤ 2 * (∑ f, w f) + 1 := by
  let C := cycleOfWalk M p hp
  let F := Finset.univ.filter (fun f : M.Face => C.faceComponent f = C.cut.component (C.leftRim i))
  let H := Finset.univ.filter (fun f : M.Face => C.faceComponent f = C.cut.component (C.rightRim i))
  have hcomp : H = Fᶜ := by
    ext f
    simp only [F, H, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsep := C.cut_separates hs i i
    constructor
    · intro h h'
      exact hsep (h'.symm.trans h)
    · intro h
      rcases C.cut_components hs.1 i (C.faceComponent f) with hi | hi
      · exact (h hi).elim
      · exact hi
  have hF : (F : Set M.Face) = leftFaces M C i := by
    ext f
    simp [F, leftFaces]
  change 3 * (∑ f ∈ F, w f) ≤ _ ∧ 3 * (∑ f ∈ H, w f) ≤ _
  rw [hcomp]
  rcases cycleOfWalk_partition M p hm hs hp he i with hh | hh
  · have heq : F = S := Finset.coe_injective (hF.trans hh)
    rw [heq]
    exact ⟨hS, hSc⟩
  · have heq : F = Sᶜ := Finset.coe_injective (hF.trans (hh.trans (Finset.coe_compl S).symm))
    rw [heq, compl_compl]
    exact ⟨hSc, hS⟩

/-- A triangulated sphere of radius at most `r` has a balanced cycle of
length at most `2*r+1`, with the balance rounded by one third of a unit. -/
theorem exists_balanced_cycle_of_radius (hm : SimplePrimal M) (hs : M.Sphere)
    (htri : ∀ f, M.perimeter f ≤ 3) (w : M.Face → ℕ) (hw : ∀ f, w f ≤ 1)
    (hpos : 1 < ∑ f, w f) (root : M.Vertex) {r : ℕ}
    (hrad : ∀ v, (primal M).dist v root ≤ r) :
    ∃ (n : ℕ) (i : Fin n) (C : M.Cycle (Fin n)), n ≤ 2 * r + 1 ∧
      3 * faceWeight M C w (C.cut.component (C.leftRim i)) ≤ 2 * (∑ f, w f) + 1 ∧
      3 * faceWeight M C w (C.cut.component (C.rightRim i)) ≤ 2 * (∑ f, w f) + 1 := by
  obtain ⟨T, hle, ht, hdist⟩ := exists_bfs_tree (primal_connected M hs.1 hm) root
  obtain ⟨d, S, c, hc, he, hl, h₁, h₂, _⟩ := exists_fundamental_separator M hm hs hle ht htri w hw hpos
  have hlen : c.length ≤ 2 * r + 1 := by
    rw [hl]
    have h := ht.connected.dist_triangle (u := M.tail d) (v := root) (w := M.head d)
    rw [dist_comm (u := root) (v := M.head d), hdist, hdist] at h
    have h₁ := hrad (M.tail d)
    have h₂ := hrad (M.head d)
    omega
  let i : Fin c.length := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hc.three_le_length⟩
  exact ⟨c.length, i, cycleOfWalk M c hc, hlen, balanced_faceWeight_of_boundary M hm hs hc he w h₁ h₂ i⟩

end FiveMinus.Miller
