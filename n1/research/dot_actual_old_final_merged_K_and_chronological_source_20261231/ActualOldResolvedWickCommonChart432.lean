import ActualOldFirstSharpWickReadAgreement432
import ActualFiniteColorCommonChartPath432

/-! Same selected actual old physical primitive labels across
two held numerical charts. This directly reuses the existing
finite countable-color path subtype and the actual old centered
Slot equivalence. No independently selected finite keep set or
new endpoint reindex. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}

def actualOldResolvedColorChartPath432 {I J K Q:Type}
    (A B:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃B.Path i j)
    (keep:∀i j,Finset (A.Path i j))
    (f:K≃I×Fin 3)(g:Q≃J×Fin 3):ActualOldResolvedPath432 K Q Read where
  bank:=actualFinitePathReindex432 (actualFiniteColorChartMatrix432 A B shape keep) f g
  reads:=actualFinitePathReindexReads432 (actualFiniteColorChartReads432 A B shape keep) f g

theorem actualOldResolvedColorChartPathType432 {I J K Q:Type}
    (A B:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃B.Path i j)
    (keep:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3)
    (i:K)(j:Q):
    (actualOldResolvedColorPath432 A keep f g).bank.Path i j=
      (actualOldResolvedColorChartPath432 A B shape keep f g).bank.Path i j:=rfl

theorem actualOldResolvedColorChartReads432 {I J K Q:Type}
    {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree)
    (keep:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3)
    (i:K)(j:Q)(p:(actualOldResolvedColorPath432 A keep f g).bank.Path i j):
    (actualOldResolvedColorPath432 A keep f g).reads i j p=
      (actualOldResolvedColorChartPath432 A B h.shape keep f g).reads i j p:=
  actualFiniteColorChartReadEq432 A B agree h keep (f i) (g j) p

theorem actualOldResolvedColorChartCoeffEq432 {I J K Q:Type}
    {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree)
    (keep:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3)
    (i:K)(j:Q)(p:(actualOldResolvedColorPath432 A keep f g).bank.Path i j)
    (hp:∀e∈(actualOldResolvedColorPath432 A keep f g).reads i j p,agree e):
    (actualOldResolvedColorPath432 A keep f g).bank.coef i j p=
      (actualOldResolvedColorChartPath432 A B h.shape keep f g).bank.coef i j p:=
  actualFiniteColorChartCoeffEq432 A B agree h keep (f i) (g j) p hp

/-- Direct actual nine-field finite old primitive chart
resolution, using the SAME base W keep subtypes for W' and W.
The structural path types therefore coincide for actual O/C
composition and chosen assignment. -/
def actualOldResolveWickOnChart432 (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    {W W':ActualPhysicalWickPrimitiveBank N M Read}
    (h:ActualPhysicalWickReadAgreement432 W W' agree)
    (keep:ActualOldPrimitiveFiniteSelection432 N M W):ActualOldResolvedWick432 N M Read:=
  let f:=actualOldCenteredFineSlotEquiv432 N L cutF
  let g:=actualOldCenteredCoarseSlotEquiv432 M cutC
  ⟨actualOldResolvedColorChartPath432 W.Pplus W'.Pplus h.plus.shape keep.Pplus f f,
    actualOldResolvedColorChartPath432 W.J W'.J h.J.shape keep.J f f,
    actualOldResolvedColorChartPath432 W.Pminus W'.Pminus h.minus.shape keep.Pminus f f,
    actualOldResolvedColorChartPath432 W.P W'.P h.P.shape keep.P f f,
    actualOldResolvedColorChartPath432 W.Pc W'.Pc h.Pc.shape keep.Pc f f,
    actualOldResolvedColorChartPath432 W.M0 W'.M0 h.M0.shape keep.M0 f f,
    actualOldResolvedColorChartPath432 W.Mc W'.Mc h.Mc.shape keep.Mc f f,
    actualOldResolvedColorChartPath432 W.Ep W'.Ep h.Ep.shape keep.Ep g f,
    actualOldResolvedColorChartPath432 W.Eh W'.Eh h.Eh.shape keep.Eh f g⟩

end
end Step17Source.Occupied.Marked
