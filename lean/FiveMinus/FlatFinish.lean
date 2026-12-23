module

public import FiveMinus.FlatCompletePorts
public import FiveMinus.LocalComplete
public import FiveMinus.FlatHost
public import FiveMinus.FlatApply
public import FiveMinus.FlatWheel

@[expose] public section

noncomputable section
namespace FiveMinus
open PlaneMap PlaneMap.RotationSystem Discharge Certificate SimpleGraph
open scoped Classical
universe u

def ExcludeHole : Prop :=
  ∀ {k l : ℕ} {H : SimpleGraph (Fin k)}
    {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {o : Outside H W} {d : Decomposition G o l}
    {s : Finset (Sym2 (Fin k ⊕ Fin d.m))} {hs : d.original = ordinary s} {p : Piece s},
    FlatHole (d := d) o p → d.Witness s hs p →
    Fintype.card W + p.order ≤ Fintype.card V → False

theorem flatExclusion_of_wheel (certificate : ExcludeHole.{u}) :
    FlatExclusion.{u} := by
  intro D inst M P h noniso noFour short W unmarked
  let G := P.actualGraph noFour
  let S : FlatSite P := {
    core := ⟨fun i => P.number (.inr (W.certificateName i)),fun _ _ e =>
      W.name_injective G (Sum.inr.inj (P.number.injective e))⟩
    off := fun _ => P.number_off _ }
  have stars (i : Fin 10) := h.unmarked_star noniso (W.certificateName i)
    (unmarked _ (W.certificateNumber G i).property)
  obtain ⟨T,⟨X⟩⟩ := S.hasExposure h.1
    (fun i j => (P.mem_neighbors _ _).symm.trans (W.certificate_edges G i j))
    (fun i => (stars i).1) (fun i => (stars i).2)
  obtain ⟨simple,k,m,B,U,fin,o,ho,Q,hm,fit,⟨w⟩⟩ := h
  exact certificate (d := B.decomp o ho Q hm fit)
    (X.hole B simple o ho Q hm fit) w
    (by rw [Fintype.card_sum,Fintype.card_fin]; exact le_rfl)

theorem uniform_of_certificate (certificate : ExcludeHole.{u}) :
    UniformInterval.{u} :=
  uniform_of_flat (flatExclusion_of_wheel certificate)
end FiveMinus
