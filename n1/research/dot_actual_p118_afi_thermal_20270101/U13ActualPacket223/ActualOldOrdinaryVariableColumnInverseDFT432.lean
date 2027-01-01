import ActualOldOrdinaryVariableColumnReflected432
import ActualOldOrdinaryVariableAliasTransferBounds432
/-! Original variable m literal column inverse cell transform and
reflected transpose. Same true h_L^m; actual AF/AG source file is
missing, so this is a reconstructed column, not a fabricated reentry. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableColumnIDFT432(L m:ℕ)(hL:0<L)[NeZero L](p:HistMomentum):
    (actualOldOrdinaryCellIDFT432 L p).mulVec (actualOldOrdinaryVariableColumnLiteral432 L m p)=
      actualOldOrdinaryVariableAliasT432 L m p:=by
  funext l
  change (∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹/(L:ℂ)^2*
    actualOldOrdinaryVariableColumnLiteral432 L m p r)=_
  calc
    _=(∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*
      actualOldOrdinaryVariableColumnLiteral432 L m p r)/(L:ℂ)^2:=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl;intro r _;ring
    _=_:=actualOldOrdinaryVariableColumnAliasExact432 L m hL p l

theorem actualOldOrdinaryVariableColumnDFT432(L m:ℕ)(hL:0<L)[NeZero L](p:HistMomentum):
    (actualOldOrdinaryCellDFT432 L p).mulVec (actualOldOrdinaryVariableAliasT432 L m p)=
      actualOldOrdinaryVariableColumnLiteral432 L m p:=by
  rw [←actualOldOrdinaryVariableColumnIDFT432 L m hL p,Matrix.mulVec_mulVec,
    (actualOldOrdinaryCellDFTInverse432 L hL p).2,Matrix.one_mulVec]

theorem actualOldOrdinaryVariableColumnReflectedVec432(L m:ℕ)(hL:0<L)(hodd:L%2=1)[NeZero L](p:HistMomentum):
    (actualOldOrdinaryVariableColumnLiteral432 L m (-p)) ᵥ* actualOldOrdinaryCellDFT432 L p=
      actualOldOrdinaryVariableAliasT432 L m p:=by
  funext l
  change (∑r:HistAlias L,actualOldOrdinaryVariableColumnLiteral432 L m (-p) r*
    (actualAliasPhysicalPhase432 L p l r/(L:ℂ)^2))=_
  calc
    _=(∑r:HistAlias L,actualAliasPhysicalPhase432 L p l r*
      actualOldOrdinaryVariableColumnLiteral432 L m (-p) r)/(L:ℂ)^2:=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl;intro r _;ring
    _=_:=actualOldOrdinaryVariableColumnReflected432 L m hL hodd p l

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableColumnIDFT432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableColumnDFT432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableColumnReflectedVec432
