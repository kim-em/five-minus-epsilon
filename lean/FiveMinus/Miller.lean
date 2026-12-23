module

public import FiveMinus.MillerShortening

@[expose] public section

/-! A short cycle separator for a triangulated sphere rotation system. -/

namespace FiveMinus.Miller
open Finset SimpleGraph PlaneMap
open scoped BigOperators Classical

noncomputable section

variable {D : Type*} [Fintype D] (M : RotationSystem D)

private theorem geodesic_short_cut {r u v : M.Vertex} (hm : SimplePrimal M) (hs : M.Sphere)
    (htri : ∀ f, M.perimeter f ≤ 3) (w : M.Face → ℕ) (hpos : 1 < ∑ f, w f)
    (p : (primal M).Walk r u) (q : (primal M).Walk r v) (hp : p.length = (primal M).dist r u)
    (hq : q.length = (primal M).dist r v) (hle : p.length ≤ q.length) (hadj : (primal M).Adj u v)
    {z : M.Vertex} {c : (primal M).Walk z z} {S : Set M.Face} (hc : c.IsCycle)
    (he : c.edgeSet = (boundary M S).edgeSet)
    (hbase : c.edgeSet = {s(u,v)} ∪ p.edgeSet ∪ q.edgeSet)
    (hw₁ : 3 * regionWeight M w S ≤ 2 * (∑ f, w f) + 1)
    (hw₂ : 3 * regionWeight M w Sᶜ ≤ 2 * (∑ f, w f) + 1) :
    ∃ (z' : M.Vertex) (c' : (primal M).Walk z' z') (U : Set M.Face),
      c'.IsCycle ∧ c'.edgeSet = (boundary M U).edgeSet ∧
      c'.length ≤ 4 * (Nat.sqrt (Fintype.card M.Vertex / 2) + 1) ∧
      Balanced (∑ f, w f) (regionWeight M w U) := by
  obtain ⟨d, hd⟩ := M.tail_surjective v
  have hheight : 0 < (primal M).dist (M.tail d) r := by
    by_contra! h
    rw [hd, dist_comm, ← hq] at h
    have hq0 : q.length = 0 := Nat.eq_zero_of_le_zero h
    have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero (hle.trans h)
    have hv := q.getVert_length
    have hu := p.getVert_length
    rw [hq0, Walk.getVert_zero] at hv
    rw [hp0, Walk.getVert_zero] at hu
    exact hadj.ne (hu.symm.trans hv)
  have hh : (primal M).dist (M.tail d) r = q.length := by rw [hd, dist_comm, hq]
  rcases level_cycle_or_band M hm htri r d hs w hpos hheight with
    ⟨i, z', c', _, _, hc', he', hl', hb'⟩ | ⟨a, b, hab, hb, ha', hb', hlen⟩
  · exact ⟨z', c', levelFaces M hm htri r d i, hc', he', hl', hb'⟩
  · let A := levelFaces M hm htri r d a
    let B := levelFaces M hm htri r d b
    obtain ⟨X, merge, hX, hbX⟩ := exists_balanced_shortcut M w
      (levelFaces_mono M hm htri r d hab.le) ha' hb' hw₁ hw₂
    have hXe : (boundary M X).edgeSet = c.edgeSet := by
      have hbX' := (boundary_eq_iff M hs.1 hm).mpr hX
      exact (congrArg SimpleGraph.edgeSet hbX').trans he.symm
    have hbq : b ≤ q.length := hb.trans_eq hh
    obtain ⟨z', c', hc', he', hl'⟩ := shortcut_cycle M hm htri d hd p q hs hp hq hle hadj
      hab hbq hc hXe.symm (hXe.trans hbase) merge
    exact ⟨z', c', shortcutRegion M A B X merge, hc', he', hl'.trans hlen, hbX⟩

/-- A simple triangulated sphere has a cycle with length at most four times
one plus the square root of half its order, balancing zero-one face weights to within the
rounding of one third of a unit. -/
theorem exists_short_separator [Nonempty D] (hm : SimplePrimal M) (hs : M.Sphere)
    (htri : ∀ f, M.perimeter f ≤ 3) (w : M.Face → ℕ) (hw : ∀ f, w f ≤ 1) (hpos : 1 < ∑ f, w f) :
    ∃ (n : ℕ) (i : Fin n) (C : M.Cycle (Fin n)), n ≤ 4 * (Nat.sqrt (M.vertexCount / 2) + 1) ∧
      3 * faceWeight M C w (C.cut.component (C.leftRim i)) ≤ 2 * (∑ f, w f) + 1 ∧
      3 * faceWeight M C w (C.cut.component (C.rightRim i)) ≤ 2 * (∑ f, w f) + 1 := by
  obtain ⟨d, a, S, p, q, c, hcForm, hc, he, hp, hq, hS, hSc⟩ :=
    exists_geodesic_separator M hm hs htri w hw hpos
  have hadj : (primal M).Adj (M.tail d) (M.head d) := ⟨hm.no_loop d, d, rfl, rfl⟩
  have hbase : c.edgeSet = {s(M.tail d,M.head d)} ∪ p.edgeSet ∪ q.edgeSet := by
    rw [hcForm, Walk.edgeSet_cons, Walk.edgeSet_append, Walk.edgeSet_reverse, Sym2.eq_swap,
      Set.insert_eq, Set.union_assoc]
  have hw₁ : 3 * regionWeight M w (S : Set M.Face) ≤ 2 * (∑ f, w f) + 1 := by
    simpa [regionWeight] using hS
  have hw₂ : 3 * regionWeight M w (S : Set M.Face)ᶜ ≤ 2 * (∑ f, w f) + 1 := by
    have hcompl : regionWeight M w (S : Set M.Face)ᶜ = ∑ f ∈ Sᶜ, w f := by
      unfold regionWeight
      apply sum_congr _ (fun _ _ => rfl)
      ext f
      simp
    rwa [hcompl]
  have hshort : ∃ (z' : M.Vertex) (c' : (primal M).Walk z' z') (U : Set M.Face),
      c'.IsCycle ∧ c'.edgeSet = (boundary M U).edgeSet ∧
      c'.length ≤ 4 * (Nat.sqrt (Fintype.card M.Vertex / 2) + 1) ∧
      Balanced (∑ f, w f) (regionWeight M w U) := by
    rcases le_total p.length q.length with h | h
    · exact geodesic_short_cut M hm hs htri w hpos p q hp hq h hadj hc he hbase hw₁ hw₂
    · have hbase' : c.edgeSet = {s(M.head d,M.tail d)} ∪ q.edgeSet ∪ p.edgeSet := by
        rw [hbase, Sym2.eq_swap, Set.union_assoc, Set.union_assoc, Set.union_comm q.edgeSet p.edgeSet]
      exact geodesic_short_cut M hm hs htri w hpos q p hq hp h hadj.symm hc he hbase' hw₁ hw₂
  obtain ⟨z', c', U, hc', he', hl', hU⟩ := hshort
  let F := univ.filter (fun f : M.Face => f ∈ U)
  have hF : (F : Set M.Face) = U := by ext f; simp [F]
  have hsum : (∑ f ∈ F, w f) + ∑ f ∈ Fᶜ, w f = ∑ f, w f := sum_add_sum_compl F w
  have hF₁ : 3 * (∑ f ∈ F, w f) ≤ 2 * (∑ f, w f) + 1 := hU.2
  have hlow : (∑ f, w f) ≤ 3 * (∑ f ∈ F, w f) + 1 := hU.1
  have hF₂ : 3 * (∑ f ∈ Fᶜ, w f) ≤ 2 * (∑ f, w f) + 1 := by omega
  let i : Fin c'.length := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hc'.three_le_length⟩
  have hpart : c'.edgeSet = (boundary M F).edgeSet := by rwa [hF]
  refine ⟨c'.length, i, cycleOfWalk M c' hc', ?_, balanced_faceWeight_of_boundary M hm hs hc' hpart w hF₁ hF₂ i⟩
  rwa [M.vertexCount_eq]

/-- Give weight one to a specified set of faces, such as the old faces of a
disc after a cap has been attached. -/
theorem exists_short_separator_for_faces [Nonempty D] (hm : SimplePrimal M)
    (hs : M.Sphere) (htri : ∀ f, M.perimeter f ≤ 3) (old : Finset M.Face) (ho : 1 < old.card) :
    ∃ (n : ℕ) (i : Fin n) (C : M.Cycle (Fin n)), n ≤ 4 * (Nat.sqrt (M.vertexCount / 2) + 1) ∧
      3 * (old.filter (fun f => C.faceComponent f = C.cut.component (C.leftRim i))).card ≤ 2 * old.card + 1 ∧
      3 * (old.filter (fun f => C.faceComponent f = C.cut.component (C.rightRim i))).card ≤ 2 * old.card + 1 := by
  let w (f : M.Face) : ℕ := if f ∈ old then 1 else 0
  have htotal : ∑ f, w f = old.card := by
    simp [w]
  obtain ⟨n, i, C, hl, hlw, hrw⟩ := exists_short_separator M hm hs htri w
    (fun f => by by_cases hf : f ∈ old <;> simp [w, hf]) (htotal.symm ▸ ho)
  have hwt (c : C.cut.Component) :
      faceWeight M C w c = (old.filter (fun f => C.faceComponent f = c)).card := by
    simp only [faceWeight, w, ← sum_filter, sum_const, filter_filter, nsmul_eq_mul, mul_one, Nat.cast_id]
    congr 1
    ext f
    simp [and_comm]
  exact ⟨n, i, C, hl, by rwa [hwt, htotal] at hlw, by rwa [hwt, htotal] at hrw⟩

end

end FiveMinus.Miller
