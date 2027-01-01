import ActualOldNativeMfAliasProductBound432
import ActualHistoryCumulativeFilterUniform432
import ActualOldNativeMfCellFourierDecay432

/-! Literal actual T metric Gram uniform cap. The original
fine-cell L^4 factor is paid by two genuine corrected L^-2
alias bounds, then the complete squared alias mass; no extra
L^4 count from a volume or discarded support. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeNegativeAliasWeight432(step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (l:HistAlias step.L):
    actualHistAliasWeight432 step.L step.J (actualOrdinaryNegativeAlias step l)=
      actualHistAliasWeight432 step.L step.J l:=by
  change actualHistAliasWeight432 step.L step.J (actualHistAliasFlip432 step.L l)=_
  exact actualHistAliasFlipWeight432 step.L step.J hOdd l

theorem actualOldNativeTMetricGramEntryBound432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum)(T H:ℝ)(hT:0≤T)(hH:0≤H)
    (hOdd:step.L%2=1)(hJ:1≤step.J)
    (hTa:∀l a b,‖actualRegularTAlias S step p l a b‖≤
      T/(step.L:ℝ)^2*actualHistAliasWeight432 step.L step.J l)
    (hTd:∀l a b,‖actualRegularTAlias S step (-p) l a b‖≤
      T/(step.L:ℝ)^2*actualHistAliasWeight432 step.L step.J l)
    (hHi:∀l a b,‖actualModifiedHinv S row.σfine (histAliasMomentum step.L p l) a b‖≤H)
    (a b:HistTwo):
    ‖actualTMetricGram S step row p a b‖≤
      36*T^2*H*(∑' z:ℤ,actualHistIntegerWeight432 z)^4:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  let W:=actualHistAliasWeight432 step.L step.J
  have hW:∀l,0≤W l:=actualHistAliasWeightNonnegative432 step.L step.J
  let B:=fun l:HistAlias step.L=>T/(step.L:ℝ)^2*W l
  have hB:∀l,0≤B l:=fun l=>mul_nonneg (div_nonneg hT (sq_nonneg _)) (hW l)
  have hdual:∀l i j,‖actualRegularTAliasDual S step p l i j‖≤B l:=by
    intro l i j
    unfold actualRegularTAliasDual
    rw [Matrix.transpose_apply]
    exact (hTd (actualOrdinaryNegativeAlias step l) j i).trans_eq (by unfold B W;rw [actualOldNativeNegativeAliasWeight432 step hOdd])
  have hprod:∀l,‖(actualRegularTAliasDual S step p l*
      actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)*
      actualRegularTAlias S step p l) a b‖≤(36:ℝ)*(B l)^2*H:=by
    intro l
    have h1:=actualOldNativeMfMatMulEntryBound432
      (actualRegularTAliasDual S step p l) (actualModifiedHinv S row.σfine (histAliasMomentum step.L p l))
      (B l) H (hB l) hH (hdual l) (hHi l)
    have h2:=actualOldNativeMfMatMulEntryBound432
      (actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine (histAliasMomentum step.L p l))
      (actualRegularTAlias S step p l) ((Fintype.card HistTwo:ℝ)*B l*H) (B l)
      (mul_nonneg (mul_nonneg (by positivity) (hB l)) hH) (hB l) h1 (hTa l) a b
    have hc:Fintype.card HistTwo=6:=by decide
    exact h2.trans_eq (by rw [hc];norm_num;ring)
  unfold actualTMetricGram
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_natCast]
  simp only [Matrix.sum_apply]
  calc
    _≤(step.L:ℝ)^4 * ∑l:HistAlias step.L,
      ‖(actualRegularTAliasDual S step p l*
      actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)*
      actualRegularTAlias S step p l) a b‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(step.L:ℝ)^4*∑l:HistAlias step.L,36*(B l)^2*H:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _=>hprod l) (by positivity)
    _=36*T^2*H*∑l:HistAlias step.L,(W l)^2:=by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      unfold B
      field_simp [hL.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 step.L step.J hJ) (by positivity)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTMetricGramEntryBound432
