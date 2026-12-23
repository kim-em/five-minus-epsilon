module

public import FiveMinus.DiscDegree
public import FiveMinus.PlaneMapNested
public import FiveMinus.PlaneMapWitness

@[expose] public section

/-! The face fillings of a bounded witness, indexed in the original sphere. -/

noncomputable section

namespace FiveMinus.PlaneMap.RotationSystem

open SimpleGraph Finset
open scoped Classical

universe u

/-- The inner faces receiving the long-face discount. -/
def Disc.longInnerFaces {X : Type u} [Fintype X] {U : RotationSystem X} (Q : U.Disc) :=
  (Q.innerFaces.filter (fun f => 4 ≤ U.perimeter f)).card

namespace Regions

variable {D V : Type u} [Fintype D] [Fintype V] {G : SimpleGraph V} {M : RotationSystem D}
variable (h : M.Sphere) (d : M.Regions)

/-- Lift the boundary of a cycle cut of a disc to the original sphere. -/
def lift (b : (side d).Regions) : M.Regions :=
  ⟨b.1, d.2.1.liftLeftCycle h d.2.2 b.2.1, b.2.2⟩

theorem lift_rimLength (b : (side d).Regions) :
    k h (lift h d b) = k (disc h d).sphere b :=
  d.2.1.liftSideCycle_rimLength h d.2.2 b.2.1 b.2.2

theorem lift_area (b : (side d).Regions)
    (inside : b.2.1.faceComponent (disc h d).outside ≠ b.2.1.cut.component (b.2.1.leftRim b.2.2)) :
    n h (lift h d b) = n (disc h d).sphere b :=
  d.2.1.liftSideCycle_area h d.2.2 b.2.1 b.2.2 inside

private theorem numberedFilling_inside {X : Type u} [Fintype X] {U : RotationSystem X}
    {S : U.Retained} (A : S.Facial) (P : U.Disc)
    (keeps : ∀ a, U.face a = P.outside → a ∈ S.darts) {f : S.map.Face}
    (hf : f ≠ S.outsideFace P keeps) :
    (A.numberedFilling f).2.1.faceComponent P.outside ≠
      (A.numberedFilling f).2.1.cut.component
        ((A.numberedFilling f).2.1.leftRim (A.numberedFilling f).2.2) := by
  intro ha
  let e := Fintype.equivFin (S.FaceDarts f)
  have hF := ((A.fillingCycle f).reverseNumbered_faceComponent e.symm P.outside
    (e (Retained.Facial.fillingIndex f))).mp ha
  rw [Equiv.symm_apply_apply] at hF
  exact hf (((A.faceOwner_eq_iff P.sphere f P.outside).mpr hF).symm.trans
    ((A.faceOwner_outside_iff P keeps P.outside).mpr rfl))

section Witness

variable (simple : M.SimpleEdges) (e : M.underlyingGraph ≃g G)
    (hp : G.IsPlanar) (closed : ContractionClosed.{u}) (eu : EulerBound.{0})
    (tri : ∀ f, M.perimeter f = 3)
    (small : n h d ≤ N) (pos : 0 < m h d)
    (p : Piece (disc h d).graph.edgeFinset)
    (w : Witness h d simple e hp closed eu tri small pos p)

local notation "P₀" => disc h d
local notation "d₀" => decomposition h d simple e hp closed eu tri small pos

theorem piece_host :
    components (P₀).graph.edgeFinset ≤ (P₀).graph.comap
      (Function.Embedding.sumMap (Function.Embedding.refl _) (finCongr (show (d₀).m = (P₀).order
        from rfl)).toEmbedding) := by
  intro a b hab
  have he : (P₀).graph.Adj a b := mem_edgeFinset.mp hab.1
  cases a <;> cases b <;> exact he

abbrev witnessMap :=
  (P₀).pieceRetained (p := p) d₀ rfl

variable (hk : k h d ≤ K) (col : G.Coloring (Fin 5))

include w in
abbrev witnessFacial : (witnessMap h d simple e hp closed eu tri small pos p).Facial :=
  (P₀).pieceFacial d₀ w rfl (piece_host h d simple e hp closed eu tri small pos) col
    (d.2.1.side_simpleEdges h simple _)

include w in
abbrev witnessKeeps :=
  (P₀).pieceGraph_keeps_rim p (show (d₀).m = (P₀).order from rfl) w.rim

include w in
abbrev witnessDisc : (witnessMap h d simple e hp closed eu tri small pos p).map.Disc :=
  (witnessFacial h d simple e hp closed eu tri small pos p w col).skeletonDisc P₀
    (witnessKeeps h d simple e hp closed eu tri small pos p w)

local notation "T₀" => witnessMap h d simple e hp closed eu tri small pos p
local notation "A₀" => witnessFacial h d simple e hp closed eu tri small pos p w col
local notation "Q₀" => witnessDisc h d simple e hp closed eu tri small pos p w col

include w in
theorem witnessDisc_rimLength : (Q₀).rimLength = k h d :=
  (A₀).outside_perimeter P₀ _

include w in
theorem witnessDisc_order : (Q₀).order = p.order :=
  (P₀).piece_order d₀ w rfl (piece_host h d simple e hp closed eu tri small pos) col
    (d.2.1.side_simpleEdges h simple _)

include w col in
theorem witnessDisc_edges : (T₀).map.edgeCount = p.edges.card :=
  (P₀).piece_edgeCount d₀ w rfl (piece_host h d simple e hp closed eu tri small pos) col
    (d.2.1.side_simpleEdges h simple _)

private theorem witnessFilling_area (f : (T₀).map.Face) (hf : f ∈ (Q₀).innerFaces) :
    n h (lift h d ((A₀).numberedFilling f)) = ((A₀).filling (P₀).sphere f).area :=
  (lift_area h d _ (numberedFilling_inside A₀ P₀ _ (mem_erase.mp hf).1)).trans
    ((A₀).numberedFilling_area (P₀).sphere f)

private theorem witnessFilling_rimLength (f : (T₀).map.Face) :
    k h (lift h d ((A₀).numberedFilling f)) = ((A₀).filling (P₀).sphere f).rimLength :=
  (lift_rimLength h d _).trans ((A₀).numberedFilling_rimLength (P₀).sphere f)

private theorem witnessFilling_order (f : (T₀).map.Face) (hf : f ∈ (Q₀).innerFaces) :
    m h (lift h d ((A₀).numberedFilling f)) = ((A₀).filling (P₀).sphere f).order := by
  have hl := triangles h (lift h d ((A₀).numberedFilling f)) tri
  have hr := ((A₀).filling (P₀).sphere f).triangulated_area
    ((A₀).filling_triangulated P₀ _ (d.2.1.leftDisc_triangulated h d.2.2 tri) (mem_erase.mp hf).1)
  rw [witnessFilling_area h d simple e hp closed eu tri small pos p w col f hf,
    witnessFilling_rimLength h d simple e hp closed eu tri small pos p w col f] at hl
  omega

include w hk in
theorem realiseWitness :
    ∃ s : Area.Skeleton (n h) (k h) (m h) d,
      s.order = p.order ∧ s.edges = p.edges.card ∧
      Area.longFaceCount (k h) s.face = (Q₀).longInnerFaces := by
  have eqo := witnessDisc_order h d simple e hp closed eu tri small pos p w col
  have eqe := witnessDisc_edges h d simple e hp closed eu tri small pos p w col
  have chord (ha : (Q₀).order = 0) :
      1 ≤ Area.defect (P₀).rimLength (Q₀).order (T₀).map.edgeCount := by
    rw [eqo, eqe]
    exact w.chord (P₀).length (eqo.symm ▸ ha)
  have single (ha : (Q₀).order = 1) :
      2 ≤ Area.defect (P₀).rimLength (Q₀).order (T₀).map.edgeCount := by
    rw [eqo, eqe]
    exact singleton h d simple e hp closed eu tri small pos p w hk col (eqo.symm ▸ ha)
  let sk := (A₀).areaSkeleton P₀ _ (n h) (k h) (m h) d
    (d.2.1.leftDisc_triangulated h d.2.2 tri) rfl rfl rfl
    (fun f _ => lift h d ((A₀).numberedFilling f))
    (witnessFilling_area h d simple e hp closed eu tri small pos p w col)
    (fun f _ => witnessFilling_rimLength h d simple e hp closed eu tri small pos p w col f)
    (witnessFilling_order h d simple e hp closed eu tri small pos p w col) chord single
  refine ⟨sk, eqo, eqe, ?_⟩
  apply (A₀).areaSkeleton_longFaceCount

include hk in
/-- Transfer membership of the retained critical disc to its spherical-region skeleton. -/
theorem realiseWitness_member (C : CriticalClass)
    (member : C.member (Q₀).rimLength (Q₀).order (T₀).map.edgeCount (Q₀).longInnerFaces) :
    ∃ s : Area.Skeleton (n h) (k h) (m h) d,
      C.member (k h d) s.order s.edges (Area.longFaceCount (k h) s.face) := by
  obtain ⟨s, hs, he, hf⟩ := realiseWitness h d simple e hp closed eu tri small pos p w hk col
  refine ⟨s, ?_⟩
  rw [hs, he, hf]
  simpa only [witnessDisc_rimLength h d simple e hp closed eu tri small pos p w col,
    witnessDisc_order h d simple e hp closed eu tri small pos p w col,
    witnessDisc_edges h d simple e hp closed eu tri small pos p w col] using member

end Witness

/-- Membership of each canonical retained witness disc provides the global realisation data. -/
theorem realise_of_witnessDisc_members (h : M.Sphere) (simple : M.SimpleEdges)
    (e : M.underlyingGraph ≃g G) (hp : G.IsPlanar) (closed : ContractionClosed.{u})
    (eu : EulerBound.{0}) (tri : ∀ f, M.perimeter f = 3) (C : CriticalClass) (col : G.Coloring (Fin 5))
    (membership : ∀ (d : M.Regions) (small : n h d ≤ N), k h d ≤ K → ∀ (pos : 0 < m h d)
      (p : Piece (disc h d).graph.edgeFinset) (w : Witness h d simple e hp closed eu tri small pos p),
      let Q := witnessDisc h d simple e hp closed eu tri small pos p w col
      let T := witnessMap h d simple e hp closed eu tri small pos p
      C.member Q.rimLength Q.order T.map.edgeCount Q.longInnerFaces) :
    Realise h simple e hp closed eu tri C := by
  intro d small hk pos p w
  exact realiseWitness_member h d simple e hp closed eu tri small pos p w hk col C
    (membership d small hk pos p w)

end Regions
end FiveMinus.PlaneMap.RotationSystem
