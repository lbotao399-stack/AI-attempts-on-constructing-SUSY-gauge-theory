import ActualOldRegisterPositiveRowsUnified432
import ActualOrdinaryA0ComplexCellSeam432

/-! Literal M_f cell differentiation by finite physical alias
and matrix contractions. J contour differentiability is enough;
the outgoing dual is evaluated at negative momentum and transposed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeJEntryDifferentiableAt432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)(p:HistMomentum)
    (h:∀i j,DifferentiableAt ℂ (fun q=>actualEllSymbol S σ cd B q i j) p)
    (i:HistDoubledTwo)(j:HistTwo):
    DifferentiableAt ℂ (fun q=>actualJSymbol S σ cd B q i j) p:=by
  cases i with
  | inl i=>exact differentiableAt_const _
  | inr i=>exact h i j

theorem actualOldNativeMfCellDifferentiableAt432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(p:HistMomentum)
    (hJi:∀l:HistAlias step.L,∀i j,DifferentiableAt ℂ
      (fun q=>actualJSymbol S row.σfine row.cdfine row.fineRoot q i j) (histAliasMomentum step.L p l))
    (hHi:∀l:HistAlias step.L,∀i j,DifferentiableAt ℂ
      (fun q=>actualModifiedHinv S row.σfine q i j) (histAliasMomentum step.L p l))
    (hT:∀l:HistAlias step.L,∀i j,DifferentiableAt ℂ
      (fun q=>actualRegularTAlias S step q l i j) p)
    (hJo:∀i j,DifferentiableAt ℂ
      (fun q=>actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot q i j) (-p))
    (a b:HistDoubledTwo):
    DifferentiableAt ℂ (fun q=>actualOrdinaryMfCell S step row r q a b) p:=by
  simp only [actualOrdinaryMfCell,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply DifferentiableAt.fun_sum
  intro l hl
  apply DifferentiableAt.mul
  · apply DifferentiableAt.cexp
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro i hi
    exact (((actualHistCoordAnalyticAt432 i _).comp
      (actualHistAliasAnalyticAt432 step.L l p)).differentiableAt).mul_const _
  · simp only [actualOrdinaryMf,actualComplexSymbolDual,Matrix.transpose_apply,Matrix.mul_apply]
    apply DifferentiableAt.fun_sum
    intro i hi
    apply DifferentiableAt.mul
    · apply DifferentiableAt.fun_sum
      intro j hj
      apply DifferentiableAt.mul
      · apply DifferentiableAt.fun_sum
        intro k hk
        apply DifferentiableAt.mul
        · have hh: DifferentiableAt ℂ ((fun q=>actualJSymbol S row.σfine row.cdfine row.fineRoot q a k) ∘
            (fun q=>histAliasMomentum step.L q l)) p:=
            (hJi l a k).comp p (actualHistAliasAnalyticAt432 step.L l p).differentiableAt
          exact hh
        · exact (hHi l k j).comp p (actualHistAliasAnalyticAt432 step.L l p).differentiableAt
      · exact hT l j i
    · exact (hJo b i).comp p differentiableAt_id.neg

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellDifferentiableAt432
