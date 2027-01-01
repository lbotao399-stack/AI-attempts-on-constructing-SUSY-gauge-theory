import ActualOldLaterHeldReadToken432
import ActualOldPhysicalAssignmentPullReadEq432

/-! Actual finite selection of all NINE cumulative corrected role
banks, with the same original base keep labels in each held chart.
This is the precise ho/hc source consumed by p_next, not new
independent O/C matrices or unconstrained chart shape. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open ActualFinitePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}

def actualOldResolvedPrimitiveChartAgreement432 {I J K Q:Type}
    {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree)
    (keep:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3):
    ActualFinitePathReadAgreement432
      (actualOldResolvedColorPath432 A keep f g).reads
      (actualOldResolvedColorChartPath432 A B h.shape keep f g).reads agree where
  shape _ _:=Equiv.refl _
  reads i j p:=actualOldResolvedColorChartReads432 h keep f g i j p
  weight i j p:=actualFiniteColorChartWeightEq432 A B agree h keep (f i) (g j) p
  coeff i j p hp:=actualOldResolvedColorChartCoeffEq432 h keep f g i j p hp

structure ActualOldResolvedWickReadAgreement432 (W W':ActualOldResolvedWick432 N M Read)
    (agree:Read→Prop) where
  plus:ActualFinitePathReadAgreement432 W.Pplus.reads W'.Pplus.reads agree
  J:ActualFinitePathReadAgreement432 W.J.reads W'.J.reads agree
  minus:ActualFinitePathReadAgreement432 W.Pminus.reads W'.Pminus.reads agree
  P:ActualFinitePathReadAgreement432 W.P.reads W'.P.reads agree
  Pc:ActualFinitePathReadAgreement432 W.Pc.reads W'.Pc.reads agree
  M0:ActualFinitePathReadAgreement432 W.M0.reads W'.M0.reads agree
  Mc:ActualFinitePathReadAgreement432 W.Mc.reads W'.Mc.reads agree
  Ep:ActualFinitePathReadAgreement432 W.Ep.reads W'.Ep.reads agree
  Eh:ActualFinitePathReadAgreement432 W.Eh.reads W'.Eh.reads agree

def actualOldResolveWickOnChartReadAgreement432 (L:ℕ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    {W W':ActualPhysicalWickPrimitiveBank N M Read}
    (h:ActualPhysicalWickReadAgreement432 W W' agree)
    (keep:ActualOldPrimitiveFiniteSelection432 N M W):
    ActualOldResolvedWickReadAgreement432
      (actualOldResolveWick432 N M L cutF cutC W keep)
      (actualOldResolveWickOnChart432 L cutF cutC h keep) agree:=
  let f:=actualOldCenteredFineSlotEquiv432 N L cutF
  let g:=actualOldCenteredCoarseSlotEquiv432 M cutC
  ⟨actualOldResolvedPrimitiveChartAgreement432 h.plus keep.Pplus f f,
    actualOldResolvedPrimitiveChartAgreement432 h.J keep.J f f,
    actualOldResolvedPrimitiveChartAgreement432 h.minus keep.Pminus f f,
    actualOldResolvedPrimitiveChartAgreement432 h.P keep.P f f,
    actualOldResolvedPrimitiveChartAgreement432 h.Pc keep.Pc f f,
    actualOldResolvedPrimitiveChartAgreement432 h.M0 keep.M0 f f,
    actualOldResolvedPrimitiveChartAgreement432 h.Mc keep.Mc f f,
    actualOldResolvedPrimitiveChartAgreement432 h.Ep keep.Ep g f,
    actualOldResolvedPrimitiveChartAgreement432 h.Eh keep.Eh f g⟩

namespace ActualOldResolvedWickReadAgreement432
variable {W W':ActualOldResolvedWick432 N M Read}

def physicalOpen(H:ActualOldResolvedWickReadAgreement432 W W' agree):
    ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W).reads
      (actualOldResolvedOpen432 N M W').reads agree:=
  ActualFinitePathReadAgreement432.physicalOpen H.plus H.J H.Pc H.minus H.P H.Ep H.Eh

def physicalPair(H:ActualOldResolvedWickReadAgreement432 W W' agree):
    ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W).reads
      (actualOldResolvedPair432 N M W').reads agree:=
  ActualFinitePathReadAgreement432.physicalPair H.plus H.J H.Pc H.minus H.P H.M0 H.Mc

end ActualOldResolvedWickReadAgreement432

end
end Step17Source.Occupied.Marked
