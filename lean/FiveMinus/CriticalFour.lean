module

public import FiveMinus.CriticalDisc
public import FiveMinus.ChartTests
public import FiveMinus.InteriorShortFaces

@[expose] public section

/-! The four-fives obstruction applies to a critical disc once facial
triangles exclude the cycle with both diagonals. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem.Disc

open Equiv Finset SimpleGraph
open scoped Classical

universe u

variable {D : Type u} [Fintype D] {M : RotationSystem D} (P : M.Disc)

private theorem consecutive_spokes_of_triangle (hs : M.SimpleEdges) (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) {a b : D}
    (ht : M.tail a = M.tail b) (inside : M.tail a ∉ P.rim)
    (edge : M.underlyingGraph.Adj (M.head a) (M.head b)) :
    M.rot a = b ∨ M.rot b = a := by
  obtain ⟨hne, e, he₁, he₂⟩ := edge
  let f : Fin 3 → D := ![a, e, M.rev b]
  let vertices : Fin 3 → M.Vertex := ![M.tail a, M.head a, M.head b]
  have tails (j : Fin 3) : M.tail (f j) = vertices j := by
    fin_cases j
    · rfl
    · exact he₁
    · rfl
  have h₁ : M.tail a ≠ M.head a := hs.noLoop a
  have h₂ : M.tail a ≠ M.head b := fun h => hs.noLoop b (ht.symm.trans h)
  have injective : Function.Injective (M.tail ∘ f) := by
    intro j k h
    change M.tail (f j) = M.tail (f k) at h
    rw [tails, tails] at h
    fin_cases j <;> fin_cases k <;> simp_all [vertices]
  have chain (j : Fin 3) : M.head (f j) = M.tail (f (finRotate 3 j)) := by
    fin_cases j
    · exact he₁.symm
    · exact he₂
    · exact (congrArg M.tail (M.rev_invol b)).trans ht.symm
  let C := Cycle.ofShortDarts (M := M) (n := 3) (by decide) f injective chain
    (fun j => by fin_cases j <;> decide)
  have chordless : C.Chordless := C.chordless_of_noDiagonal hs (by
    intro j k h
    have hn : j ≠ k := fun h' => h.ne (congrArg (M.tail ∘ C.forward) h')
    change k = finRotate 3 j ∨ j = finRotate 3 k
    fin_cases j <;> fin_cases k <;> first | exact (hn rfl).elim | decide)
  rcases ShortCutInduction.facial_of_short_interior P ind len C 0 (by decide) inside chordless with
    trace | trace
  · have h := trace.step (2 : Fin 3)
    change M.rot (M.rev (M.rev b)) = a at h
    rw [M.rev_invol] at h
    exact .inr h
  · have h := trace.step (1 : Fin 3)
    change M.rot (M.rev (M.rev a)) = M.rev (M.rev b) at h
    rw [M.rev_invol, M.rev_invol] at h
    exact .inl h

private theorem rotation_three {X : Type*} (r : Perm X) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ab : r a = b ∨ r b = a) (ac : r a = c ∨ r c = a) (bc : r b = c ∨ r c = b)
    {x : X} (hx : r.SameCycle a x) :
    x = a ∨ x = b ∨ x = c := by
  have closed {p q s : X} (hp : r p = q) (hq : r q = s) (hs : r s = p) (z : X) :
      (r z = p ∨ r z = q ∨ r z = s) = (z = p ∨ z = q ∨ z = s) := by
    apply propext
    constructor
    · rintro (h | h | h)
      · exact .inr (.inr (r.injective (h.trans hs.symm)))
      · exact .inl (r.injective (h.trans hp.symm))
      · exact .inr (.inl (r.injective (h.trans hq.symm)))
    · rintro (rfl | rfl | rfl)
      · exact .inr (.inl hp)
      · exact .inr (.inr hq)
      · exact .inl hs
  rcases ab with hab' | hba'
  · have hca' := ac.resolve_left (fun h => hbc (hab'.symm.trans h))
    have hbc' := bc.resolve_right (fun h => hab (hca'.symm.trans h))
    exact (hx.apply_eq_of_apply_eq (f := fun z => z = a ∨ z = b ∨ z = c)
      (closed hab' hbc' hca')) ▸ Or.inl rfl
  · have hcb' := bc.resolve_left (fun h => hac (hba'.symm.trans h))
    have hac' := ac.resolve_right (fun h => hbc (r.injective (hba'.trans h.symm)))
    have h : x = a ∨ x = c ∨ x = b :=
      (hx.apply_eq_of_apply_eq (f := fun z => z = a ∨ z = c ∨ z = b)
        (closed hac' hcb' hba')) ▸ Or.inl rfl
    exact h.elim Or.inl (fun e => .inr e.symm)

private theorem degree_three_of_spoke_triangles (hs : M.SimpleEdges)
    (ind : P.ShortCutInduction) (len : ∀ f, 3 ≤ M.perimeter f) {a b c : D}
    (htb : M.tail a = M.tail b) (htc : M.tail a = M.tail c)
    (inside : M.tail a ∉ P.rim)
    (ab : M.underlyingGraph.Adj (M.head a) (M.head b))
    (ac : M.underlyingGraph.Adj (M.head a) (M.head c))
    (bc : M.underlyingGraph.Adj (M.head b) (M.head c)) :
    M.underlyingGraph.degree (M.tail a) = 3 := by
  have rab := consecutive_spokes_of_triangle P hs ind len htb inside ab
  have rac := consecutive_spokes_of_triangle P hs ind len htc inside ac
  have rbc := consecutive_spokes_of_triangle P hs ind len (htb.symm.trans htc) (htb ▸ inside) bc
  have hab : a ≠ b := fun h => ab.ne (congrArg M.head h)
  have hac : a ≠ c := fun h => ac.ne (congrArg M.head h)
  have hbc : b ≠ c := fun h => bc.ne (congrArg M.head h)
  have hre : M.underlyingGraph.neighborFinset (M.tail a) =
      {M.head a, M.head b, M.head c} := by
    ext x
    rw [mem_neighborFinset]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, d, hd, rfl⟩
      have horbit : M.rot.SameCycle a d := M.tail_eq_iff.mp hd.symm
      rcases rotation_three M.rot hab hac hbc rab rac rbc horbit with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hs.noLoop a, a, rfl, rfl⟩
      · exact ⟨fun h => hs.noLoop b (htb.symm.trans h), b, htb.symm, rfl⟩
      · exact ⟨fun h => hs.noLoop c (htc.symm.trans h), c, htc.symm, rfl⟩
  rw [← card_neighborFinset_eq_degree, hre,
    card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ab.ne, ac.ne⟩),
    card_pair bc.ne]

/-- Both diagonals of a four-cycle through an interior vertex would make
each pair of spokes at the first vertex consecutive, forcing degree three. -/
theorem degree_three_of_interior_K4 (hs : M.SimpleEdges) (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) (v : Fin 4 ↪ M.Vertex)
    (inside : v 0 ∉ P.rim)
    (step : ∀ i, M.underlyingGraph.Adj (v i) (v (i + 1)))
    (diag₁ : M.underlyingGraph.Adj (v 0) (v 2)) (diag₂ : M.underlyingGraph.Adj (v 1) (v 3)) :
    M.underlyingGraph.degree (v 0) = 3 := by
  obtain ⟨_, a, ha₁, ha₂⟩ := step 0
  obtain ⟨_, b, hb₁, hb₂⟩ := diag₁
  obtain ⟨_, c, hc₁, hc₂⟩ := (step 3).symm
  rw [← ha₁]
  apply degree_three_of_spoke_triangles P hs ind len (ha₁.trans hb₁.symm) (ha₁.trans hc₁.symm)
  · exact ha₁.symm ▸ inside
  · rw [ha₂, hb₂]
    exact step 1
  · rw [ha₂, hc₂]
    exact diag₂
  · rw [hb₂, hc₂]
    exact step 2

/-- A critical disc satisfying the bounds on its proper cuts has no cycle
of four interior degree-five vertices. -/
theorem noFourFives_of_critical (crit : P.Critical) (ind : P.ShortCutInduction)
    (len : ∀ f, 3 ≤ M.perimeter f) : P.NoFourFives := by
  rcases crit with ⟨hs, k, m, B, W, inst, o, ho, Q, hm, fit, ⟨w⟩⟩
  let _ : Fintype W := inst
  intro a b c d hab hac had hbc hbd hcd ab bc cd da ha hb hc hd
  let name : Fin 4 → Fin P.order := ![a, b, c, d]
  have inj : Function.Injective name := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [name]
  let v : Fin 4 ↪ M.Vertex :=
    ⟨fun i => P.number (.inr (name i)), fun _ _ h => inj (Sum.inr.inj (P.number.injective h))⟩
  have inside (i : Fin 4) : v i ∉ P.rim := P.number_off (name i)
  have step (i : Fin 4) : M.underlyingGraph.Adj (v i) (v (i + 1)) := by
    change P.graph.Adj (.inr (name i)) (.inr (name (i + 1)))
    apply (P.mem_neighbors _ _).mp
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact da
  let iso : P.graph ≃g M.underlyingGraph := ⟨P.number, Iff.rfl⟩
  have five (i : Fin 4) : M.underlyingGraph.degree (v i) = 5 := by
    change M.underlyingGraph.degree (iso (.inr (name i))) = 5
    rw [iso.degree_eq, P.graph_degree_eq]
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  apply B.noFourFives o ho Q hm fit w v inside step five
  rintro ⟨ac, bd⟩
  have small := degree_three_of_interior_K4 P hs ind len v (inside 0) step ac bd
  exact (by decide : (5 : ℕ) ≠ 3) ((five 0).symm.trans small)

end FiveMinus.PlaneMap.RotationSystem.Disc
