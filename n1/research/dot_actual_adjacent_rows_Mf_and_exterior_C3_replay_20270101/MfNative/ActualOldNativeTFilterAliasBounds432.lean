import ActualOldNativeMfAliasProductBound432
import ActualHistoryCumulativeFilterUniform432

/-! Actual one-step centered box and line quantitative aliases,
same original J and literal f1/f2 definitions. The negative
alias uses the true odd centered flip, not a new label. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

def actualOldNativeBoxAliasConstant432 (J:ℕ)(w:ℝ):ℝ:=
  (Real.exp w*actualHistAliasLineConstant432 w)^(4*J)

theorem actualOldNativeTBoxAliasBounds432(step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(l:HistAlias step.L)(w:ℝ)(hw:0≤w)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w):
    ‖histLocalBoxPower step (histAliasMomentum step.L p l)‖≤
      actualOldNativeBoxAliasConstant432 step.J w*actualHistAliasWeight432 step.L step.J l ∧
    ‖histLocalBoxPower step (-(histAliasMomentum step.L p l))‖≤
      actualOldNativeBoxAliasConstant432 step.J w*actualHistAliasWeight432 step.L step.J l:=by
  constructor
  · exact actualHistCommonBoxAliasDecay432 step.L step.J hOdd p l w hw hx hy
  · rw [←actualHistAliasFlipMomentum432 step.L hOdd p l]
    have h:=actualHistCommonBoxAliasDecay432 step.L step.J hOdd (-p)
      (actualHistAliasFlip432 step.L l) w hw (by simpa using hx) (by simpa using hy)
    rw [actualHistAliasFlipWeight432 step.L step.J hOdd] at h
    exact h

theorem actualOldNativeTLineAliasBound432(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(w:ℝ)(hw:0≤w)
    (hy:∀i,|(p i).im|≤w)(i:Fin 4):
    ‖histLine step.L (-(histAliasMomentum step.L p l)) i‖≤(step.L:ℝ)*Real.exp w:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hi:|((-(histAliasMomentum step.L p l)) i).im|≤w/(step.L:ℝ):=by
    simp only [Pi.neg_apply,Complex.neg_im,abs_neg]
    rw [actualHistAliasImag432 step.L step.hL,abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right (hy i) hL.le
  have he:Real.exp ((step.L:ℝ)*|((-(histAliasMomentum step.L p l)) i).im|)≤Real.exp w:=by
    apply Real.exp_le_exp.mpr
    simpa [mul_comm] using (le_div_iff₀ hL).mp hi
  exact (actualHistLineProbabilityCap432 step.L (-(histAliasMomentum step.L p l)) i).trans
    (mul_le_mul_of_nonneg_left he hL.le)

theorem actualOldNativeTF1AliasBound432(step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(l:HistAlias step.L)(w:ℝ)(hw:0≤w)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)(a b:Fin 4):
    ‖histF1Diag step (-(histAliasMomentum step.L p l)) a b‖≤
      (actualOldNativeBoxAliasConstant432 step.J w*Real.exp w)*(step.L:ℝ)*
        actualHistAliasWeight432 step.L step.J l:=by
  have hB:0≤actualOldNativeBoxAliasConstant432 step.J w:=by
    unfold actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hW:0≤actualHistAliasWeight432 step.L step.J l:=by unfold actualHistAliasWeight432;positivity
  unfold histF1Diag
  rw [Matrix.diagonal_apply]
  split
  · rename_i hab
    subst a
    unfold histFilter
    rw [norm_mul]
    have hb:‖histBox step.L (-(histAliasMomentum step.L p l))^step.J‖≤
      actualOldNativeBoxAliasConstant432 step.J w*actualHistAliasWeight432 step.L step.J l:=
        (actualOldNativeTBoxAliasBounds432 step hOdd p l w hw hx hy).2
    exact (mul_le_mul hb (actualOldNativeTLineAliasBound432 step p l w hw hy b) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [norm_zero]; positivity

theorem actualOldNativeTF2AliasBound432(step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(l:HistAlias step.L)(w:ℝ)(hw:0≤w)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)(a b:HistTwo):
    ‖histF2Diag step (-(histAliasMomentum step.L p l)) a b‖≤
      (actualOldNativeBoxAliasConstant432 step.J w*Real.exp (2*w))*(step.L:ℝ)^2:=by
  have hB:0≤actualOldNativeBoxAliasConstant432 step.J w:=by
    unfold actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hW:actualHistAliasWeight432 step.L step.J l≤1:=by
    unfold actualHistAliasWeight432
    apply Finset.prod_le_one
    · intro i _;positivity
    · intro i _
      exact pow_le_one₀ (by positivity) ((inv_le_one₀ (by positivity)).mpr (by linarith [abs_nonneg (actualHistAliasRealOffset432 step.L l i)]))
  unfold histF2Diag
  rw [Matrix.diagonal_apply]
  split
  · rename_i hab
    subst a
    unfold histF2Entry
    rw [norm_mul,norm_prod]
    have hb:= (actualOldNativeTBoxAliasBounds432 step hOdd p l w hw hx hy).2
    have hb':‖histLocalBoxPower step (-(histAliasMomentum step.L p l))‖≤
      actualOldNativeBoxAliasConstant432 step.J w:=
      hb.trans (mul_le_of_le_one_right hB hW)
    have hl:∏i∈b.val,‖histLine step.L (-(histAliasMomentum step.L p l)) i‖≤
      ((step.L:ℝ)*Real.exp w)^2:=by
      have h:=Finset.prod_le_prod (s:=b.val) (fun i _=>norm_nonneg (histLine step.L (-(histAliasMomentum step.L p l)) i))
        (fun i _=>actualOldNativeTLineAliasBound432 step p l w hw hy i)
      simpa [b.property] using h
    exact (mul_le_mul hb' hl (Finset.prod_nonneg fun _ _=>norm_nonneg _) hB).trans_eq
      (by rw [two_mul,Real.exp_add];ring)
  · rw [norm_zero];positivity

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTBoxAliasBounds432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTLineAliasBound432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTF1AliasBound432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTF2AliasBound432
