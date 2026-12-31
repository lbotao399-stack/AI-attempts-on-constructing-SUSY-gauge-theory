import ActualOrdinaryRegularDualColumnSymbol432
import ActualHistoryIntegerMomentumPeriod432
import ActualHistoryExteriorD2D1432

/-! Exact literal alias filter exterior identities used in corrected
(8.21). No division by vanishing fine or coarse q, no generic filter
hypothesis. The actual centered integer aliases give true line chain
at both k and -k; all six actual sorted faces and four columns are
checked by finite expansion. Source-only before isolated replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualOrdinaryDualAliasQLine432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(i:Fin 4):
    histQ (histAliasMomentum step.L p l) i*
      histLine step.L (histAliasMomentum step.L p l) i=histQ p i:=by
  let d:ActualHistoryIntShift432:=fun i=>((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)
  have he:histAliasMomentum step.L p l=
      histScale step.L (actualHistoryMomentumTranslate432 p d):=by
    funext j
    unfold histAliasMomentum histScale actualHistoryMomentumTranslate432 d
    push_cast
    ring
  rw [he,actualHistLineQChain432 step.L step.hL,actualHistQPeriod432]

theorem actualOrdinaryDualAliasQLineNeg432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(i:Fin 4):
    histQ (-(histAliasMomentum step.L p l)) i*
      histLine step.L (-(histAliasMomentum step.L p l)) i=histQ (-p) i:=by
  let d:ActualHistoryIntShift432:=fun i=>-(((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ))
  have he:-(histAliasMomentum step.L p l)=
      histScale step.L (actualHistoryMomentumTranslate432 (-p) d):=by
    funext j
    unfold histAliasMomentum histScale actualHistoryMomentumTranslate432 d
    simp only [Pi.neg_apply,Int.cast_neg]
    push_cast
    ring
  rw [he,actualHistLineQChain432 step.L step.hL,actualHistQPeriod432]

private theorem actualHistTwoCasesLocal432 (I:HistFace 2):
    I=actualHistFace01_432 ∨ I=actualHistFace02_432 ∨ I=actualHistFace03_432 ∨
    I=actualHistFace12_432 ∨ I=actualHistFace13_432 ∨ I=actualHistFace23_432:=by
  revert I
  decide

/-- Actual two-form filter commutes with curvature differential
across the true line-chain at each alias. Works even when the filter
is zero; no inverse needed. -/
theorem actualOrdinaryExteriorFilterForward432
    (step:ActualOrdinaryHistoryStep)(k p:HistMomentum)
    (hline:∀i,histQ k i*histLine step.L k i=histQ p i):
    histF2Diag step k*histD1 k=histD1 p*histF1Diag step k:=by
  ext I j
  have hl0:=hline 0
  have hl1:=hline 1
  have hl2:=hline 2
  have hl3:=hline 3
  rcases actualHistTwoCasesLocal432 I with rfl|rfl|rfl|rfl|rfl|rfl <;>
    fin_cases j <;>
    simp [histF2Diag,histF1Diag,Matrix.diagonal_mul,Matrix.mul_diagonal,
      histF2Entry,histLocalBoxPower,histFilter,histD1,
      actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
      actualHistFace12_432,actualHistFace13_432,actualHistFace23_432,
      Finset.sum_insert,Finset.sum_singleton,Finset.prod_insert,Finset.filter_insert,
      ←hl0,←hl1,←hl2,←hl3] <;> ring

theorem actualOrdinaryAliasExteriorForward432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):
    histF2Diag step (histAliasMomentum step.L p l)*histD1 (histAliasMomentum step.L p l)=
      histD1 p*histF1Diag step (histAliasMomentum step.L p l):=
  actualOrdinaryExteriorFilterForward432 step _ p (actualOrdinaryDualAliasQLine432 step p l)

/-- Analytic sharp identity at actual same-lift negative momentum. -/
theorem actualOrdinaryAliasExteriorDual432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):
    histD1star (histAliasMomentum step.L p l)*histF2Diag step (-(histAliasMomentum step.L p l))=
      histF1Diag step (-(histAliasMomentum step.L p l))*histD1star p:=by
  have h:=congrArg Matrix.transpose (actualOrdinaryExteriorFilterForward432 step
    (-(histAliasMomentum step.L p l)) (-p) (actualOrdinaryDualAliasQLineNeg432 step p l))
  simpa only [Matrix.transpose_mul,histD1star,histF2Diag,histF1Diag,
    Matrix.diagonal_transpose] using h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryDualAliasQLine432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryDualAliasQLineNeg432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryAliasExteriorForward432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryAliasExteriorDual432
