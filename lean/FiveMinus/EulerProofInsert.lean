module

public import FiveMinus.EulerProofArc
public import FiveMinus.EulerProofTrace
public import FiveMinus.EulerProofFaces
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-! Inserting an edge between two boundary vertices of a face with radial neighborhoods. -/

noncomputable section
open Set Function Metric AffineMap FiveMinus

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (d : PlaneDrawing G)

/-- Near the vertex the drawing trace consists of the initial radial segments to its ports. -/
def RadialAt (v : V) (r : ℝ) (port : G.Dart → ℂ) : Prop :=
  0 < r ∧ (∀ e : G.Dart, e.fst = v → Dist.dist (port e) (d.complexPos v) = r) ∧
    ∀ z ∈ Metric.ball (d.complexPos v) r, z ∈ d.trace G.edgeSet ↔ z = d.complexPos v ∨
      ∃ e : G.Dart, e.fst = v ∧ z ∈ range (_root_.Path.segment (d.complexPos v) (port e))

private theorem on_port_of_radial_intersection {p q w : ℂ} (hqw : Dist.dist p q < Dist.dist p w)
    (t u : unitInterval) (ht : 0 < (t : ℝ))
    (he : _root_.Path.segment p q t = _root_.Path.segment p w u) :
    q ∈ range (_root_.Path.segment p w) := by
  have hdist := congrArg (fun z : ℂ => Dist.dist z p) he
  simp only [_root_.Path.segment_apply, dist_lineMap_left, Real.norm_eq_abs,
    abs_of_nonneg t.property.1, abs_of_nonneg u.property.1] at hdist
  have hul : (u : ℝ) < t := by
    exact lt_of_mul_lt_mul_right (hdist.symm.trans_lt (mul_lt_mul_of_pos_left hqw ht)) dist_nonneg
  let s : unitInterval := ⟨(u : ℝ) / t, div_nonneg u.property.1 ht.le,
    (div_le_one ht).mpr hul.le⟩
  refine ⟨s, ?_⟩
  have htst : (t : ℝ) * (s : ℝ) = u := by
    change (t : ℝ) * ((u : ℝ) / t) = u
    rw [mul_comm, div_mul_cancel₀ _ ht.ne']
  have hh : lineMap p (lineMap p w (s : ℝ)) (t : ℝ) = lineMap p q (t : ℝ) := by
    rw [lineMap_lineMap_right, htst]
    exact he.symm
  simp only [lineMap_apply_module', add_left_inj] at hh
  have h := congrArg (fun z : ℂ => (t : ℝ)⁻¹ • z) hh
  simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_left_inj, _root_.Path.segment_apply,
    lineMap_apply_module']
    using h

private theorem radial_segment_into_face [Finite V] {v : V} {r : ℝ} {port : G.Dart → ℂ}
    (hv : d.RadialAt v r port) {f : TraceFace (d.trace G.edgeSet)}
    (hcl : d.complexPos v ∈ closure f.carrierIn) :
    ∃ q ∈ f.carrierIn, ∃ α : _root_.Path (d.complexPos v) q,
      Injective α ∧ range α ⊆ insert (d.complexPos v) f.carrierIn := by
  let p := d.complexPos v
  obtain ⟨q, hqB, hq⟩ := mem_closure_iff.mp hcl (Metric.ball p r)
    Metric.isOpen_ball (Metric.mem_ball_self hv.1)
  have hpG : p ∈ d.trace G.edgeSet := d.mem_trace.mpr (.inl (mem_range_self v))
  have hqG := ConnectedComponents.carrierIn_subset f hq
  have hpq : p ≠ q := fun h => hqG (h ▸ hpG)
  let α := _root_.Path.segment p q
  have hinj := _root_.Path.segment_injective_of_ne hpq
  have hαball : ∀ t : unitInterval, α t ∈ Metric.ball p r := by
    intro t
    change _root_.Path.segment p q t ∈ Metric.ball p r
    exact (convex_ball p r).segment_subset (Metric.mem_ball_self hv.1) hqB
      ((_root_.Path.range_segment p q) ▸ mem_range_self t)
  have hα (t : unitInterval) (ht : 0 < t) : α t ∉ d.trace G.edgeSet := by
    intro h
    rcases (hv.2.2 (α t) (hαball t)).mp h with hh | ⟨e, he, u, hu⟩
    · exact ht.ne' (hinj (hh.trans α.source.symm))
    · have hqw : Dist.dist p q < Dist.dist p (port e) := by
        rw [_root_.dist_comm p q, _root_.dist_comm p (port e), hv.2.1 e he]
        exact hqB
      exact hqG ((hv.2.2 q hqB).mpr (.inr
        ⟨e, he, on_port_of_radial_intersection hqw t u ht hu.symm⟩))
  let I := α '' Ioc 0 1
  have hI : IsPreconnected I := isPreconnected_Ioc.image _ α.continuous.continuousOn
  have hI' : I ⊆ (d.trace G.edgeSet)ᶜ := by
    rintro z ⟨t, ht, rfl⟩
    exact hα t ht.1
  have hqI : q ∈ I := ⟨1, ⟨zero_lt_one, le_rfl⟩, α.target⟩
  have hIf : I ⊆ f.carrierIn := by
    rw [ConnectedComponents.carrierIn_eq_connectedComponentIn hq]
    exact hI.subset_connectedComponentIn hqI hI'
  refine ⟨q, hq, α, hinj, ?_⟩
  rintro z ⟨t, rfl⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
  · subst t
    rw [α.source]
    exact mem_insert _ _
  · exact mem_insert_of_mem _ (hIf ⟨t, ⟨ht, le_top⟩, rfl⟩)

/-- With radial neighborhoods at two boundary vertices, an open face provides a simple
insertion arc whose interior misses the drawing trace. -/
theorem exists_insertion_arc_of_radial [Finite V] {a b : V} {r s : ℝ} {port : G.Dart → ℂ}
    (hab : a ≠ b) (ha : d.RadialAt a r port) (hb : d.RadialAt b s port)
    {f : TraceFace (d.trace G.edgeSet)} (hfa : d.complexPos a ∈ closure f.carrierIn)
    (hfb : d.complexPos b ∈ closure f.carrierIn) :
    ∃ γ : _root_.Path (d.complexPos a) (d.complexPos b), Injective γ ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → γ t ∉ d.trace G.edgeSet := by
  obtain ⟨p, hp, α, haα, hα⟩ := d.radial_segment_into_face ha hfa
  obtain ⟨q, hq, β, hbβ, hβ⟩ := d.radial_segment_into_face hb hfb
  have hneq : d.complexPos a ≠ d.complexPos b := d.complexPos_injective.ne hab
  have hsym : range β.symm ⊆ insert (d.complexPos b) f.carrierIn :=
    β.symm_range.trans_subset hβ
  have hfG : f.carrierIn ⊆ (d.trace G.edgeSet)ᶜ := ConnectedComponents.carrierIn_subset f
  have hfO : IsOpen f.carrierIn := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
    rw [ConnectedComponents.carrierIn_mk]
    exact (d.trace_isCompact (toFinite _)).isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨α', hα', hα'r⟩ :
      ∃ α' : _root_.Path (d.complexPos a) q, Injective α' ∧
        range α' ⊆ insert (d.complexPos a) f.carrierIn := by
    by_cases he : p = q
    · exact he ▸ ⟨α, haα, hα⟩
    · obtain ⟨η, hη, hηrange⟩ := exists_simple_path_of_isOpen_preconnected hfO
        (ConnectedComponents.isPreconnected_carrierIn f) hp hq he
      have haq : d.complexPos a ≠ q := fun h => hfG hq
        (h ▸ d.mem_trace.mpr (.inl (mem_range_self a)))
      obtain ⟨α', hα', hα'r⟩ := exists_simple_path_subset_union α η haα hη haq
      exact ⟨α', hα', hα'r.trans (union_subset hα (hηrange.trans (subset_insert _ _)))⟩
  obtain ⟨γ, hγ, hγr⟩ := exists_simple_path_subset_union α' β.symm hα'
    (_root_.Path.injective_symm_iff.mpr hbβ) hneq
  refine ⟨γ, hγ, ?_⟩
  intro t h0 h1
  rcases hγr (mem_range_self t) with hl | hr
  · rcases hα'r hl with h | h
    · exact (h0 (hγ (h.trans γ.source.symm))).elim
    · exact hfG h
  · rcases hsym hr with h | h
    · exact (h1 (hγ (h.trans γ.target.symm))).elim
    · exact hfG h

/-- A simple arc whose interior misses the trace gives a drawing of the added edge. -/
theorem add_edge_isPlanar_of_arc {a b : V} (hab : a ≠ b) (hmiss : ¬G.Adj a b)
    (γ : _root_.Path (d.complexPos a) (d.complexPos b)) (hγ : Injective γ)
    (hclear : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → γ t ∉ d.trace G.edgeSet) :
    (G ⊔ edge a b).IsPlanar := by
  classical
  let H := G ⊔ edge a b
  let p : _root_.Path (d.pos a) (d.pos b) :=
    (γ.map Complex.equivRealProdCLM.continuous).cast
      (Complex.equivRealProdCLM.apply_symm_apply _).symm
      (Complex.equivRealProdCLM.apply_symm_apply _).symm
  have hp_map (t : unitInterval) : Complex.equivRealProdCLM.symm (p t) = γ t := by
    change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) = γ t
    exact Complex.equivRealProdCLM.symm_apply_apply _
  have hp : Injective p := fun s t he => hγ (by
    rw [← hp_map s, ← hp_map t, he])
  have hend {u v : V} (h : H.Adj u v) (h' : ¬G.Adj u v) :
      u = a ∧ v = b ∨ u = b ∧ v = a :=
    ((edge_adj a b u v).mp ((sup_adj G _ u v).mp h |>.resolve_left h')).1
  let bez {u v : V} (h : H.Adj u v) : _root_.Path (d.pos u) (d.pos v) :=
    if hold : G.Adj u v then d.arc hold
    else if hua : u = a then
      p.cast (congrArg d.pos hua) (congrArg d.pos (by
        rcases hend h hold with ⟨_, hvb⟩ | ⟨hub, _⟩
        · exact hvb
        · exact (hab (hua.symm.trans hub)).elim))
    else
      p.symm.cast (congrArg d.pos (by
        rcases hend h hold with ⟨hua', _⟩ | ⟨hub, _⟩
        · exact (hua hua').elim
        · exact hub))
        (congrArg d.pos (by
        rcases hend h hold with ⟨hua', _⟩ | ⟨_, hva⟩
        · exact (hua hua').elim
        · exact hva))
  have hpold {u v : V} (h : H.Adj u v) (ho : G.Adj u v) : bez h = d.arc ho := dite_eq_left ho
  have hpab (h : H.Adj a b) : bez h = p := by simp [bez, hmiss]
  have hpbamiss : ¬G.Adj b a := fun h => hmiss h.symm
  have hpba (h : H.Adj b a) : bez h = p.symm := by simp [bez, hpbamiss, hab.symm]
  have hnew_clear {u v : V} (h : H.Adj u v) (hn : ¬G.Adj u v)
      (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      Complex.equivRealProdCLM.symm (bez h t) ∉ d.trace G.edgeSet := by
    rcases hend h hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hpab h, hp_map]
      exact hclear t h0 h1
    · rw [hpba h, _root_.Path.symm_apply, Function.comp_apply, hp_map]
      exact hclear _ (fun h => h1 (unitInterval.symm_eq_zero.mp h))
        (fun h => h0 (unitInterval.symm_eq_one.mp h))
  have hold_in {u v : V} (h : H.Adj u v) (ho : G.Adj u v) (t : unitInterval) :
      Complex.equivRealProdCLM.symm (bez h t) ∈ d.trace G.edgeSet := by
    rw [hpold h ho]
    exact d.mem_trace.mpr (.inr ⟨s(u,v), ho, u, v, ho, rfl, t, rfl⟩)
  refine ⟨⟨d.pos, @bez, ?_, ?_, ?_, ?_⟩⟩
  · intro u v h
    by_cases hold : G.Adj u v
    · rw [hpold h hold]
      exact d.simple hold
    · rcases hend h hold with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpab h]
        exact hp
      · rw [hpba h]
        exact _root_.Path.injective_symm_iff.mpr hp
  · intro u v h
    by_cases hold : G.Adj u v
    · rw [hpold h hold, hpold h.symm hold.symm]
      exact d.reverse hold
    · rcases hend h hold with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpab h, hpba h.symm]
      · rw [hpab h.symm, hpba h, _root_.Path.symm_symm]
  · intro u v h t h0 h1 w
    by_cases hold : G.Adj u v
    · rw [hpold h hold]
      exact d.clear hold t h0 h1 w
    · intro he
      apply hnew_clear h hold t h0 h1
      rw [he]
      exact d.mem_trace.mpr (.inl (mem_range_self w))
  · intro u v w z h k s t h0 h1 he
    by_cases hold : G.Adj u v <;> by_cases kold : G.Adj w z
    · rw [hpold h hold, hpold k kold] at he
      exact d.disjoint hold kold s t h0 h1 he
    · have ht0 : t ≠ 0 := by
        intro ht
        apply d.clear hold s h0 h1 w
        simpa only [hpold h hold, ht, (bez k).source] using he
      have ht1 : t ≠ 1 := by
        intro ht
        apply d.clear hold s h0 h1 z
        simpa only [hpold h hold, ht, (bez k).target] using he
      exact (hnew_clear k kold t ht0 ht1 (he ▸ hold_in h hold s)).elim
    · exact (hnew_clear h hold s h0 h1 (he.symm ▸ hold_in k kold t)).elim
    · rcases hend h hold with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hend k kold with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- A nonadjacent pair of boundary vertices with radial neighborhoods admits an added edge. -/
theorem add_edge_isPlanar_of_radial [Finite V] {a b : V} {r s : ℝ} {port : G.Dart → ℂ}
    (hab : a ≠ b) (hmiss : ¬G.Adj a b) (ha : d.RadialAt a r port) (hb : d.RadialAt b s port)
    {f : TraceFace (d.trace G.edgeSet)} (hfa : d.complexPos a ∈ closure f.carrierIn)
    (hfb : d.complexPos b ∈ closure f.carrierIn) : (G ⊔ edge a b).IsPlanar := by
  obtain ⟨γ, hγ, hclear⟩ := d.exists_insertion_arc_of_radial hab ha hb hfa hfb
  exact d.add_edge_isPlanar_of_arc hab hmiss γ hγ hclear

/-- The radial boundary vertices of one face in a maximal planar graph form a clique. -/
theorem adj_of_radial_boundary_of_maximal [Finite V] (hm : Maximal IsPlanar G)
    {a b : V} {r s : ℝ} {port : G.Dart → ℂ} (hab : a ≠ b)
    (ha : d.RadialAt a r port) (hb : d.RadialAt b s port)
    {f : TraceFace (d.trace G.edgeSet)} (hfa : d.complexPos a ∈ closure f.carrierIn)
    (hfb : d.complexPos b ∈ closure f.carrierIn) : G.Adj a b := by
  by_contra hmiss
  exact (lt_sup_edge G a b hab hmiss).not_ge
    (hm.2 (d.add_edge_isPlanar_of_radial hab hmiss ha hb hfa hfb) le_sup_left)

end SimpleGraph.PlaneDrawing
