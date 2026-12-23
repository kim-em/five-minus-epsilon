module

public import FiveMinus.Minimal
public import FiveMinus.Reserve
public import FiveMinus.Cone
public import FiveMinus.Critical
public import FiveMinus.Separator

@[expose] public section

/-! From disc data on a fixed sphere to a numerical reduction. -/
noncomputable section
namespace FiveMinus
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

namespace Patch
variable {l r : ℕ} (p : Patch G l r)

def cone := testCone (Finset.univ.image fun i => (p.tests i).vector)

def Witness : Prop :=
  ∃ f : StrongDual ℝ (p.D → ℝ), f (p.tests p.k).vector = 1 ∧
    (∀ y ∈ p.cone, 0 ≤ f y) ∧ f p.patch.vector = 0

structure Full : Prop where
  indicator : ∀ j, Pi.single j (1 : ℝ) ∈ p.cone
  complement : ∀ j, (p.tests p.k).vector - Pi.single j (1 : ℝ) ∈ p.cone
  positive : 0 < p.colour p.patch.vector

theorem witness (hf : p.Full) (h : ¬ p.reserve) : p.Witness := by
  have hu : (p.tests p.k).vector ∈ p.cone :=
    PointedCone.subset_hull (Finset.mem_image_of_mem _ (Finset.mem_univ p.k))
  have hi := mem_interior_of_indicator_complements hu hf.indicator hf.complement
  have hh : ¬ HasReserve p.cone (p.tests p.k).vector p.patch.vector :=
    fun hr => h ((hasReserve_testCone_image_iff (fun i => (p.tests i).vector) p.k _).mp hr)
  let ev : StrongDual ℝ (p.D → ℝ) := p.colour.toContinuousLinearMap
  refine exists_normalized_zero_witness hi hh ev p.norm ?_ hf.positive
  intro x hx
  refine nonneg_testCone ev ?_ hx
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact p.nonneg i
end Patch

/-- The first case supplies a chord. In the second case every subgraph on
the rim with positive interior order has its own cone. Only a critical
subgraph needs to supply the geometric skeleton and face decomposition. -/
def Extraction {D : Type u} (n k m : D → ℕ) (d : D) (p : Patch G L R)
    (c : CriticalClass) : Prop :=
  (∃ s : Area.Skeleton n k m d, s.order = 0) ∨
  ∃ (family : TestFamily p.D (p.tests p.k).vector) (root : family.I),
    family.cone root = p.cone ∧ family.target root = p.patch.vector ∧
    ∀ i, family.Critical i → ∃ s : Area.Skeleton n k m d,
      c.member (k d) s.order s.edges (Area.longFaceCount k s.face)

theorem Extraction.obtainSkeleton {D : Type u} {n k m : D → ℕ} {d : D}
    {p : Patch G L R} {c : CriticalClass} (ext : Extraction n k m d p c)
    (w : p.Witness) : Nonempty (Area.CriticalSkeleton n k m d) := by
  rcases ext with ⟨s, chord⟩ | ⟨family, root, hk, ht, realise⟩
  · exact ⟨⟨s, by omega⟩⟩
  have fail : ¬ HasReserve (family.cone root) (p.tests p.k).vector (family.target root) := by
    rw [hk, ht]
    obtain ⟨f, h1, hf, hz⟩ := w
    exact fun hr => (hr.eval_pos f h1 hf).ne hz.symm
  obtain ⟨i, hi⟩ := family.extract root fail
  obtain ⟨s, hs⟩ := realise i hi
  exact ⟨c.upgrade s hs⟩

/-- Required geometric data for a large sphere. Every index is a disc
in the same sphere. Only bounded positive-order discs need glued tests. -/
structure DiscSystem (G : SimpleGraph V) where
  D : Type u
  n : D → ℕ
  k : D → ℕ
  m : D → ℕ
  start : D
  initial : N ≤ n start
  rim : k start = 3
  simple : ∀ d, 3 ≤ k d
  triangles : ∀ d, n d + 2 = 2 * m d + k d
  split : ∀ d, N < n d → SeparatorStep n k d
  patch : ∀ d, n d ≤ N → k d ≤ K → 0 < m d → Patch G L R
  full : ∀ d hn hk hm, (patch d hn hk hm).Full
  critical : CriticalClass
  extract : ∀ d hn hk hm, Extraction n k m d (patch d hn hk hm) critical

theorem DiscSystem.reduction (s : DiscSystem G) : Nonempty (Reduction G L R B) := by
  obtain ⟨d, hn, hk, large⟩ :=
    boundedDisc_of_separator s.n s.k s.split s.start s.initial s.rim
  let good (i : s.D) := ∀ a b c, (s.patch i a b c).reserve
  have ext : ∀ i, 0 < s.m i → ¬ good i → Nonempty (Area.CriticalSkeleton s.n s.k s.m i) := by
    intro i _ bad
    unfold good at bad
    push Not at bad
    obtain ⟨a, b, c, h⟩ := bad
    exact (s.extract i a b c).obtainSkeleton ((s.patch i a b c).witness (s.full i a b c) h)
  obtain ⟨i, a, b, c, hi⟩ :=
    Area.exists_bounded_reserve s.simple s.triangles ext d hn hk large
  exact (s.patch i a b c).reduction (hi a b c)

end FiveMinus
