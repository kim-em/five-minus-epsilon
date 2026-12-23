module

public import FiveMinus.Annulus
public import FiveMinus.StarGlueNoncrossing
public import FiveMinus.StarGlueFrame
public import FiveMinus.Endpoint

@[expose] public section

noncomputable section
namespace FiveMinus.RimExterior.Annulus
open SimpleGraph
open scoped Classical
universe u
variable {k j a l l' : ℕ} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin j)}
    {V V' W : Type u} [Fintype V] [Fintype V'] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph V'} {o : Outside H W}
    {E : RimExterior k K (Fin k ⊕ Fin a)}
    {d : Decomposition G o l} {s : Finset (Sym2 (Fin k ⊕ Fin d.m))}
    {hs : d.original = ordinary s} {p : Piece s}

def restrict (P : E.Annulus.{u}) (Q : Backing o.G o.b)
    (ho : Function.Injective o.b) (hi : Function.Injective E.inner)
    {d' : Decomposition G' (E.annularOutside o ho hi) l'}
    {s' : Finset (Sym2 (Fin j ⊕ Fin d'.m))} {hs' : d'.original = ordinary s'}
    {q : Decomposition.OnRim K s'}
    (w : d.Witness s hs p) (C : OrdinaryGluing E H q.val.edges p.edges)
    (hq : 0 < q.val.order) (hk : 3 ≤ k) (hl : 0 < l')
    (hfit : 4 * (k + p.order) ≤ 3 * l)
    (hbelow : Fintype.card V' ≤ Fintype.card V)
    (hbudget : Fintype.card V' ≤ Fintype.card W + p.order) :
    d'.Witness s' hs' q.val :=
  (RestrictionPlan.ofFramedOrdinaryGluing C hq (P.back o Q ho).frame contractionClosed hl
    (fun R => E.composeReplacement_mem o C.outsideRim C.outsideEqs ho hi eulerBound hk
      hfit hbelow hbudget R (E.composeInsertion_noCrossing C.outsideRim C.outsideEqs
        (P.forest C.outsideRim) R.p R.nc))).inherit w
end FiveMinus.RimExterior.Annulus
