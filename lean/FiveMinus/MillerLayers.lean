module

public import FiveMinus.MillerBFS
public import FiveMinus.MillerCycle
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs

@[expose] public section

/-! The separating cycles in the distance levels of a triangulated sphere. -/

namespace FiveMinus.Miller
open SimpleGraph PlaneMap Equiv
open scoped Classical

noncomputable section

variable {D : Type*} [Fintype D] (M : RotationSystem D)

/-- A face touched by the vertices at distance strictly less than the layer. -/
def nearFaces (r : M.Vertex) (k : ℕ) : Set M.Face :=
  {f | ∃ d, M.face d = f ∧ (primal M).dist (M.tail d) r < k}

/-- Fill all components outside the explored faces except for the one
containing a designated outer face. -/
def filledLevel (r : M.Vertex) {k : ℕ} {f : M.Face} (hf : f ∉ nearFaces M r k) : Set M.Face :=
  ((dual M).componentComplMk hf : Set M.Face)ᶜ

private theorem face_corners_adj (hm : SimplePrimal M) (htri : ∀ f, M.perimeter f ≤ 3)
    {a b : D} (hab : M.face a = M.face b) :
    M.tail a = M.tail b ∨ (primal M).Adj (M.tail a) (M.tail b) := by
  let σ := M.facePerm
  have hc : {x | σ.SameCycle a x}.ncard = M.perimeter (M.face a) := by
    rw [RotationSystem.perimeter, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => M.face_eq_iff.symm.trans eq_comm)
  have hper : Function.minimalPeriod σ a ≤ 3 :=
    (σ.ncard_setOf_sameCycle a).symm.trans_le (hc.trans_le (htri (M.face a)))
  have hperPos : 0 < Function.minimalPeriod σ a :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts a)
  obtain ⟨i, hi⟩ := (M.face_eq_iff.mp hab).exists_nat_pow_eq
  let j := i % Function.minimalPeriod σ a
  have hj : σ^[j] a = b := (Function.iterate_mod_minimalPeriod_eq).trans (by
    simpa [Equiv.Perm.coe_pow] using hi)
  have hj' : j < Function.minimalPeriod σ a := Nat.mod_lt _ hperPos
  have adj (d : D) : (primal M).Adj (M.tail d) (M.tail (σ d)) :=
    ⟨by simpa [σ] using hm.no_loop d, d, rfl, (M.tail_facePerm d).symm⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h
  · rw [h, Function.iterate_zero_apply] at hj
    exact .inl (congrArg M.tail hj)
  · rw [h, Function.iterate_one] at hj
    exact .inr (hj ▸ adj a)
  · have hthree : Function.minimalPeriod σ a = 3 := by omega
    have hnext : σ b = a := by
      rw [← hj, h]
      change σ^[3] a = a
      rw [← hthree, Function.iterate_minimalPeriod]
    exact .inr ((hnext ▸ adj b).symm)

omit [Fintype D] in
private theorem face_near_mem (r : M.Vertex) {k : ℕ} {a : D}
    (ha : (primal M).dist (M.tail a) r < k) : M.face a ∈ nearFaces M r k :=
  ⟨a, rfl, ha⟩

theorem dist_le_of_near_face (hm : SimplePrimal M) (htri : ∀ f, M.perimeter f ≤ 3)
    (r : M.Vertex) {k : ℕ} {d : D} (hd : M.face d ∈ nearFaces M r k) :
    (primal M).dist (M.tail d) r ≤ k := by
  obtain ⟨a, ha, hdist⟩ := hd
  rcases face_corners_adj M hm htri ha with heq | hadj
  · rw [← heq]
    exact hdist.le
  · have hdiff := hadj.diff_dist_adj (u := r)
    rw [dist_comm (u := r) (v := M.tail d), dist_comm (u := r) (v := M.tail a)] at hdiff
    omega

omit [Fintype D] in
theorem dual_adj_or_eq (d : D) :
    (dual M).Adj (M.face d) (M.face (M.rev d)) ∨ M.face d = M.face (M.rev d) := by
  by_cases h : M.face d = M.face (M.rev d)
  · exact .inr h
  · exact .inl ⟨h, d, rfl, rfl, fun ha => (bot_adj _ _).mp ha⟩

private theorem reach_faces_at_vertex_of {U : Set M.Face} {a b : D}
    (h : M.tail a = M.tail b) (hu : ∀ d, M.tail d = M.tail a → M.face d ∈ U) :
    ((dual M).induce U).Reachable ⟨M.face a, hu a rfl⟩ ⟨M.face b, hu b h.symm⟩ := by
  obtain ⟨j, rfl⟩ := (M.tail_eq_iff.mp h).exists_nat_pow_eq
  have htail (j : ℕ) : M.tail ((M.rot ^ j) a) = M.tail a := by
    induction j with
    | zero => simp
    | succ j ih => simpa [pow_succ', Perm.mul_apply, M.tail_rot] using ih
  let memU (j : ℕ) := hu ((M.rot ^ j) a) (htail j)
  change ((dual M).induce U).Reachable ⟨M.face a, hu a rfl⟩ ⟨M.face ((M.rot ^ j) a), memU j⟩
  clear h
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : M.face ((M.rot ^ (j + 1)) a) = M.face (M.rev ((M.rot ^ j) a)) := by
      rw [pow_succ', Perm.mul_apply, face_rot M]
    rcases dual_adj_or_eq M ((M.rot ^ j) a) with hadj | heq
    · have adj : ((dual M).induce U).Adj
          ⟨M.face ((M.rot ^ j) a), memU j⟩ ⟨M.face ((M.rot ^ (j + 1)) a), memU (j + 1)⟩ := by
        change (dual M).Adj (M.face ((M.rot ^ j) a)) (M.face ((M.rot ^ (j + 1)) a))
        rwa [hs]
      exact ih.trans adj.reachable
    · have he : (⟨M.face ((M.rot ^ j) a), memU j⟩ : U) = ⟨M.face ((M.rot ^ (j + 1)) a), memU (j + 1)⟩ :=
        Subtype.ext (heq.trans hs.symm)
      exact he ▸ ih

private theorem reach_faces_at_vertex (r : M.Vertex) {k : ℕ} {a b : D}
    (h : M.tail a = M.tail b) (ha : (primal M).dist (M.tail a) r < k) :
    ((dual M).induce (nearFaces M r k)).Reachable
      ⟨M.face a, face_near_mem M r ha⟩ ⟨M.face b, face_near_mem M r (h ▸ ha)⟩ :=
  reach_faces_at_vertex_of M h (fun _ hd => face_near_mem M r (hd.symm ▸ ha))

/-- If every face incident to a walk belongs to `U`, the faces at either end
can be joined in the induced dual graph on `U`. -/
theorem reach_faces_along_walk {U : Set M.Face} {u v : M.Vertex} (p : (primal M).Walk u v)
    (hp : ∀ d, M.tail d ∈ p.support → M.face d ∈ U) {a b : D} (ha : M.tail a = u) (hb : M.tail b = v) :
    ((dual M).induce U).Reachable
      ⟨M.face a, hp a (ha.symm ▸ p.start_mem_support)⟩ ⟨M.face b, hp b (hb.symm ▸ p.end_mem_support)⟩ := by
  induction p generalizing a with
  | nil => exact reach_faces_at_vertex_of M (ha.trans hb.symm) (fun _ ht => hp _ (by simp [ht, ha]))
  | @cons u x v hadj q ih =>
    obtain ⟨_, t, ht, ht'⟩ := show (primal M).Adj u x from hadj
    let hU := fun e (hh : M.tail e ∈ q.support) => hp e (by simp [hh])
    let tU : U := ⟨M.face t, hp t (by simp [ht])⟩
    let rtU : U := ⟨M.face (M.rev t), hU (M.rev t) (ht'.symm ▸ q.start_mem_support)⟩
    have h₁ := reach_faces_at_vertex_of M (ha.trans ht.symm) (fun e he => hp e (by simp [he, ha]))
    have h₂ := ih hU ht' hb
    have hmid : ((dual M).induce U).Reachable tU rtU := by
      rcases dual_adj_or_eq M t with h | h
      · exact (show ((dual M).induce U).Adj tU rtU from h).reachable
      · have he : tU = rtU := Subtype.ext h
        exact he ▸ Reachable.rfl
    exact h₁.trans (hmid.trans h₂)

/-- The faces touched by the growing vertex ball are connected in the dual. -/
theorem nearFaces_preconnected (hcon : (primal M).Connected) (r : M.Vertex) (k : ℕ) :
    ((dual M).induce (nearFaces M r k)).Preconnected := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨d, rfl, hd⟩ := ha
  obtain ⟨d', rfl, hd'⟩ := hb
  obtain ⟨z, hroot⟩ := M.tail_surjective r
  have hk : 0 < k := Nat.zero_lt_of_lt hd
  have hz : M.face z ∈ nearFaces M r k := by
    apply face_near_mem
    rw [hroot, dist_self]
    exact hk
  have reach (x : M.Vertex) : ∀ (e : D) (he : M.tail e = x) (dx : (primal M).dist x r < k),
      ((dual M).induce (nearFaces M r k)).Reachable
        ⟨M.face e, face_near_mem M r (he.symm ▸ dx)⟩ ⟨M.face z, hz⟩ := by
    induction x using (measure (fun x => (primal M).dist x r)).wf.induction with
    | h x ih =>
      intro e he dx
      by_cases hx : x = r
      · exact reach_faces_at_vertex M r (he.trans (hx.trans hroot.symm)) (he.symm ▸ dx)
      · obtain ⟨y, hadj, hy⟩ := exists_predecessor hcon r x hx
        obtain ⟨_, t, ht, ht'⟩ := show (primal M).Adj x y from hadj
        have hlt : (primal M).dist y r < (primal M).dist x r := by omega
        have htx : (primal M).dist (M.tail t) r < k := ht.symm ▸ dx
        have hty : (primal M).dist (M.tail (M.rev t)) r < k := by
          change (primal M).dist (M.head t) r < k
          rw [ht']
          exact hlt.trans dx
        have h₁ := reach_faces_at_vertex M r (he.trans ht.symm) (he.symm ▸ dx)
        have h₂ := ih y hlt (M.rev t) ht' (hlt.trans dx)
        let a : nearFaces M r k := ⟨M.face t, face_near_mem M r htx⟩
        let b : nearFaces M r k := ⟨M.face (M.rev t), face_near_mem M r hty⟩
        have hmid : ((dual M).induce (nearFaces M r k)).Reachable
            a b := by
          rcases dual_adj_or_eq M t with ha | heq
          · exact (show ((dual M).induce (nearFaces M r k)).Adj a b from ha).reachable
          · have hab : a = b := Subtype.ext heq
            exact hab ▸ Reachable.rfl
        exact h₁.trans (hmid.trans h₂)
  exact (reach (M.tail d) d rfl hd).trans (reach (M.tail d') d' rfl hd').symm

/-- If an edge separates the filled level from the designated outer component,
both of its endpoints lie at the same distance from the root. -/
theorem boundary_filledLevel_distance (hm : SimplePrimal M) (htri : ∀ f, M.perimeter f ≤ 3)
    (r : M.Vertex) {k : ℕ} {f : M.Face} (hf : f ∉ nearFaces M r k)
    {u v : M.Vertex} (hadj : (boundary M (filledLevel M r hf)).Adj u v) :
    (primal M).dist u r = k ∧ (primal M).dist v r = k := by
  obtain ⟨_, d, rfl, rfl, hdiff⟩ := hadj
  let C := (dual M).componentComplMk hf
  have hmain (d : D) (hin : M.face d ∉ C) (hout : M.face (M.rev d) ∈ C) :
      (primal M).dist (M.tail d) r = k ∧ (primal M).dist (M.head d) r = k := by
    have hne : M.face d ≠ M.face (M.rev d) := fun he => hin (he ▸ hout)
    have hdual : (dual M).Adj (M.face d) (M.face (M.rev d)) :=
      (dual_adj_or_eq M d).resolve_right hne
    have hn : M.face d ∈ nearFaces M r k := by
      by_contra h
      exact hin (ComponentCompl.mem_of_adj _ _ hout h hdual.symm)
    have hfar : M.face (M.rev d) ∉ nearFaces M r k := ComponentCompl.notMem_of_mem hout
    have ht : k ≤ (primal M).dist (M.tail d) r := by
      by_contra! h
      exact hfar ⟨M.rot d, face_rot M d, by simpa only [M.tail_rot] using h⟩
    have hh : k ≤ (primal M).dist (M.head d) r := by
      by_contra! h
      exact hfar (face_near_mem M r (a := M.rev d) h)
    have hnearHead := dist_le_of_near_face M hm htri r
      (d := M.facePerm d) (by rwa [M.face_facePerm])
    rw [M.tail_facePerm] at hnearHead
    exact ⟨le_antisymm (dist_le_of_near_face M hm htri r hn) ht, le_antisymm hnearHead hh⟩
  by_cases h : M.face d ∈ C
  · have h' : M.face (M.rev d) ∉ C := by
      change (M.face d ∉ C) ≠ (M.face (M.rev d) ∉ C) at hdiff
      exact fun hh => hdiff (propext (iff_of_false (not_not_intro h) (not_not_intro hh)))
    obtain ⟨h₁, h₂⟩ := hmain (M.rev d) h' (by rwa [M.rev_invol])
    change (primal M).dist (M.tail (M.rev (M.rev d))) r = k at h₂
    rw [M.rev_invol] at h₂
    exact ⟨h₂, h₁⟩
  · have h' : M.face (M.rev d) ∈ C := by
      by_contra hh
      exact hdiff (propext (iff_of_true h hh))
    exact hmain d h h'

private theorem componentCompl_preconnected {V : Type*} (G : SimpleGraph V) (S : Set V)
    (C : G.ComponentCompl S) : (G.induce (C : Set V)).Preconnected := by
  rintro ⟨a, ha, haC⟩ ⟨b, hb, hbC⟩
  let hom : C.toSimpleGraph →g G.induce (C : Set V) :=
    { toFun := fun v => ⟨v.val.val, v.val.property, v.property⟩, map_rel' := fun h => h }
  exact (C.reachable_toSimpleGraph (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) haC hbC).map hom

private theorem fill_preconnected {V : Type*} (G : SimpleGraph V) (hG : G.Preconnected)
    (S : Set V) (hS : (G.induce S).Preconnected) (C : G.ComponentCompl S) {r : V} (hr : r ∈ S) :
    (G.induce (C : Set V)ᶜ).Preconnected := by
  have hSsub : S ⊆ (C : Set V)ᶜ := fun v hv hC => ComponentCompl.notMem_of_mem hC hv
  have hrC : r ∉ C := hSsub hr
  have reach (a : V) (ha : a ∉ C) : (G.induce (C : Set V)ᶜ).Reachable ⟨a, ha⟩ ⟨r, hrC⟩ := by
    by_cases haS : a ∈ S
    · exact (hS ⟨a, haS⟩ ⟨r, hr⟩).map (G.induceHomOfLE hSsub).toHom
    · let B := G.componentComplMk haS
      have haB : a ∈ B := G.componentComplMk_mem haS
      have hBC : B ≠ C := fun he => ha (he ▸ haB)
      have hsub : (B : Set V) ⊆ (C : Set V)ᶜ := fun _ hb hC =>
        Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hBC) hb hC
      obtain ⟨⟨b, s⟩, hb, hs, hadj⟩ := ComponentCompl.exists_adj_boundary_pair hG ⟨r, hr⟩ B
      have hreach := (componentCompl_preconnected G S B ⟨a, haB⟩ ⟨b, hb⟩).map
        (G.induceHomOfLE hsub).toHom
      have hbs : (G.induce (C : Set V)ᶜ).Adj ⟨b, hsub hb⟩ ⟨s, hSsub hs⟩ := hadj
      have hsr := (hS ⟨s, hs⟩ ⟨r, hr⟩).map (G.induceHomOfLE hSsub).toHom
      exact hreach.trans (hbs.reachable.trans hsr)
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact (reach a ha).trans (reach b hb).symm

/-- A noninitial filled level has a simple cycle as its boundary. -/
theorem filledLevel_cycle [Nonempty D] (hm : SimplePrimal M) (hs : M.Sphere)
    (r : M.Vertex) {k : ℕ} (hk : 0 < k) {f : M.Face} (hf : f ∉ nearFaces M r k) :
    ∃ (v : M.Vertex) (c : (primal M).Walk v v), c.IsCycle ∧
      c.edgeSet = (boundary M (filledLevel M r hf)).edgeSet := by
  let C := (dual M).componentComplMk hf
  obtain ⟨d, hd⟩ := M.tail_surjective r
  have hdL : M.face d ∈ nearFaces M r k := by
    apply face_near_mem
    rwa [hd, dist_self]
  have hmain : M.face d ∈ filledLevel M r hf := fun h => ComponentCompl.notMem_of_mem h hdL
  have houter : f ∉ filledLevel M r hf := not_not_intro ((dual M).componentComplMk_mem hf)
  have hdual : (dual M).Preconnected := cotree_preconnected M hs.1 hm isAcyclic_bot
  have hin := nearFaces_preconnected M (primal_connected M hs.1 hm) r k
  have hfill : ((dual M).induce (filledLevel M r hf)).Preconnected :=
    fill_preconnected (dual M) hdual (nearFaces M r k) hin C hdL
  have hout : ((dual M).induce (filledLevel M r hf)ᶜ).Preconnected := by
    rw [filledLevel, compl_compl]
    exact componentCompl_preconnected (dual M) _ C
  exact boundary_cycle_of_connected_sides M hm hs _ hmain houter hfill hout

omit [Fintype D] in
/-- The filled regions are nested as the level increases, with the outer face fixed. -/
theorem filledLevel_mono (r : M.Vertex) {i j : ℕ} (hij : i ≤ j) {f : M.Face}
    (hi : f ∉ nearFaces M r i) (hj : f ∉ nearFaces M r j) :
    filledLevel M r hi ⊆ filledLevel M r hj := by
  have hsub : nearFaces M r i ⊆ nearFaces M r j := by
    rintro _ ⟨d, rfl, hd⟩
    exact face_near_mem M r (hd.trans_le hij)
  have he : ((dual M).componentComplMk hj).hom hsub = (dual M).componentComplMk hi :=
    ((dual M).componentComplMk_mem_hom hj hsub).choose_spec.symm
  exact Set.compl_subset_compl.mpr (he ▸ ComponentCompl.subset_hom _ hsub)

/-- Every boundary vertex is in one distance level, so its cycle costs at most
the number of vertices in that level. -/
theorem filledLevel_cycle_length_le (hm : SimplePrimal M) (htri : ∀ f, M.perimeter f ≤ 3)
    (r : M.Vertex) {k : ℕ} {f : M.Face} (hf : f ∉ nearFaces M r k) {v : M.Vertex}
    {c : (primal M).Walk v v} (hc : c.IsCycle)
    (he : c.edgeSet = (boundary M (filledLevel M r hf)).edgeSet) :
    c.length ≤ Fintype.card {x : M.Vertex // (primal M).dist x r = k} := by
  have hl (i : Fin c.length) : (primal M).dist (c.getVert i) r = k := by
    have h : s(c.getVert i, c.getVert (i.val + 1)) ∈ c.edgeSet :=
      (c.mk_mem_edges_iff_exists).mpr ⟨i, i.isLt, rfl⟩
    rw [he] at h
    exact (boundary_filledLevel_distance M hm htri r hf h).1
  let k' (i : Fin c.length) : {x : M.Vertex // (primal M).dist x r = k} := ⟨c.getVert i, hl i⟩
  have hk' : Function.Injective k' := by
    intro i j h
    exact Fin.ext (hc.getVert_injOn' i.isLt j.isLt (congrArg Subtype.val h))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective k' hk'

/-- When a vertex meets faces on both sides of a cut it is incident to a
boundary edge. -/
theorem boundary_vertex_of_incident_faces (hm : SimplePrimal M) (S : Set M.Face)
    {a b : D} (ht : M.tail a = M.tail b) (ha : M.face a ∈ S) (hb : M.face b ∉ S) :
    M.tail a ∈ (boundary M S).support := by
  by_contra hn
  obtain ⟨j, hj⟩ := (M.tail_eq_iff.mp ht).exists_nat_pow_eq
  have hInv (d : D) (hd : M.tail d = M.tail a) : (M.face (M.rot d) ∈ S) ↔ (M.face d ∈ S) := by
    rw [face_rot M]
    have hsame : (M.face d ∈ S) = (M.face (M.rev d) ∈ S) := by
      by_contra hne
      exact hn (hd ▸ ⟨M.head d, (boundary_dart_iff M hm S d).mpr hne⟩)
    exact Iff.of_eq hsame.symm
  have hTail (k : ℕ) : M.tail ((M.rot ^ k) a) = M.tail a := by
    induction k with
    | zero => simp
    | succ k ih => simpa [pow_succ', Perm.mul_apply, M.tail_rot] using ih
  have hNear (k : ℕ) : M.face ((M.rot ^ k) a) ∈ S := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (hInv _ (hTail k)).mpr ih
  exact hb (hj ▸ hNear j)

end

end FiveMinus.Miller
