import ActualOldNativeA0UniformContourDelta432
import ActualOldNativeTUniformAnalytic432
import ActualOldNativeTRealAliasSeam432

/-! Original corrected T cell, actual same lifted fine differences and
all-admitted before-L price. Exact alias denominators from the original
T theorem and same original finite ordered difference accounting. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.Elementwise

def actualTComplexCellSymbol432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:HistMomentum):
    Matrix HistTwo HistTwo ℂ:=
  ∑l:HistAlias step.L,actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r • actualRegularTAlias S step p l

def actualOldTFineDiff432 (μ:Fin 4) (f:LiftVector→Matrix HistTwo HistTwo ℂ)
    (r:LiftVector):Matrix HistTwo HistTwo ℂ:=f (actualOldFineShift432 μ r)-f r
def actualOldTOrderedFineDiff432 : List (Fin 4)→
    (LiftVector→Matrix HistTwo HistTwo ℂ)→LiftVector→Matrix HistTwo HistTwo ℂ
  | [],f => f
  | μ::rest,f => actualOldTFineDiff432 μ (actualOldTOrderedFineDiff432 rest f)

theorem actualOldTOrderedFineDifference432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (axes:List (Fin 4))(r:LiftVector)(p:HistMomentum):
    actualOldTOrderedFineDiff432 axes (fun r=>actualTComplexCellSymbol432 S step r p) r=
      ∑l:HistAlias step.L,
        (actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r *
          (axes.map (histQ (histAliasMomentum step.L p l))).prod) •
        actualRegularTAlias S step p l :=by
  induction axes generalizing r with
  | nil=>simp [actualOldTOrderedFineDiff432,actualTComplexCellSymbol432]
  | cons μ rest ih=>
    rw [actualOldTOrderedFineDiff432,actualOldTFineDiff432,ih,ih,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualOldA0CellPhaseShift432,←sub_smul,List.map_cons,List.prod_cons]
    congr 1
    unfold histQ
    ring

theorem actualOldNativeTOrderedFineDifferenceCap432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (axes:List (Fin 4))(p:HistMomentum)(r:LiftVector)(w C:ℝ)
    (hw:0≤w)(hw1:w≤1/100)(hp:p∈actualHistoryComplexBox432 w)
    (hC:0≤C)(hJ:axes.length+2≤step.J)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)
    (hA:∀l i j,‖actualRegularTAlias S step p l i j‖≤
      (C/(step.L:ℝ)^2)*actualHistAliasWeight432 step.L step.J l)(i j:HistTwo):
    ‖actualOldTOrderedFineDiff432 axes (fun r=>actualTComplexCellSymbol432 S step r p) r i j‖≤
      Real.exp (2*w)*C*((2+Real.exp 1)*(6+2*Real.pi))^axes.length*
        (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)^(axes.length+2):=by
  let L:ℝ:=step.L
  let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hQ:0≤Q:=by dsimp [Q];positivity
  have hnp:∀i,‖p i‖≤6:=actualOldNativeThinBoxNorm432 w hw1 p hp
  have hq (l:HistAlias step.L)(μ:Fin 4):‖histQ (histAliasMomentum step.L p l) μ‖≤
      Q*actualOldNativeAliasRadius432 step.L l/L:=
    actualOldNativeAliasQLinear432 step p l μ (hnp μ) ((hp μ).2.le.trans hw1)
  have hds (l:HistAlias step.L):‖(axes.map (histQ (histAliasMomentum step.L p l))).prod‖≤
      (Q*actualOldNativeAliasRadius432 step.L l/L)^axes.length:=by
    induction axes with
    | nil=>simp
    | cons μ rest ih=>
      rw [List.map_cons,List.prod_cons,List.length_cons,norm_mul,pow_succ']
      exact mul_le_mul (hq l μ) (ih (by simp at hJ; omega)) (norm_nonneg _) (by
        have h:=actualOldNativeAliasRadiusOne432 step.L l
        positivity)
  rw [actualOldTOrderedFineDifference432]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤∑l:HistAlias step.L,‖(actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r*
          (axes.map (histQ (histAliasMomentum step.L p l))).prod)*actualRegularTAlias S step p l i j‖:=norm_sum_le _ _
    _≤∑l:HistAlias step.L,Real.exp (2*w)*
        (Q*actualOldNativeAliasRadius432 step.L l/L)^axes.length*
        ((C/L^2)*actualHistAliasWeight432 step.L step.J l):=by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (actualOldNativeMfCellPhaseCap432 step r w hw p hp l hr)
        (hds l) (norm_nonneg _) (Real.exp_pos _).le) (hA l i j) (norm_nonneg _) (by
          have h:=actualOldNativeAliasRadiusOne432 step.L l
          positivity)
    _=Real.exp (2*w)*C*Q^axes.length/L^(axes.length+2)*
      ∑l:HistAlias step.L,(actualOldNativeAliasRadius432 step.L l)^axes.length*
        actualHistAliasWeight432 step.L step.J l:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [div_pow,mul_pow,pow_succ,pow_succ]
      rw [pow_add]; field_simp [hL.ne']
    _≤_:=by
      have h:=mul_le_mul_of_nonneg_left
        (actualOldNativeAliasWeightedMass432 step.L step.J axes.length hJ)
        (show 0≤Real.exp (2*w)*C*Q^axes.length/L^(axes.length+2) by positivity)
      exact h.trans_eq (by dsimp [L,Q];ring)


theorem actualOldNativeTUniformConstantNonnegative432(J K:ℕ)(κmin w:ℝ)(hmin:0<κmin):
    0≤actualOldNativeTUniformConstant432 J K κmin w:=by
  unfold actualOldNativeTUniformConstant432
  apply actualOldNativeTBeforeLConstantNonnegative432
  · exact (actualOldHistUniformGhatUpperPositive432 J κmin hmin).le.trans (le_max_left _ _)
  · exact div_pos (actualHistUniformPrincipalmPositive432 K) (by norm_num)
  · exact (show 0≤actualOldHistUniformMetricUpper432 J κmin by have hh:=actualOldHistUniformHRealLowerPositive432 J κmin hmin; unfold actualOldHistUniformMetricUpper432;positivity).trans (le_max_left _ _)
  · exact (actualOldHistUniformHScalarUpperPositive432 K κmin hmin).le
  · exact div_pos (actualOldHistUniformHRealLowerPositive432 J κmin hmin) (by norm_num)
  · positivity
  · exact hmin

theorem actualOldNativeTUniformOrderedDifference432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)
    (axes:List (Fin 4))(hAxes:axes.length+2≤step.J)
    (r:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:HistTwo):
    ‖actualOldTOrderedFineDiff432 axes (fun r=>actualTComplexCellSymbol432
      (actualOldDiagonalHistory432 steps) step r p) r i j‖≤
      Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
      ((2+Real.exp 1)*(6+2*Real.pi))^axes.length*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
       (step.L:ℝ)^(axes.length+2):=by
  apply actualOldNativeTOrderedFineDifferenceCap432
    (actualOldDiagonalHistory432 steps) step axes p r w
    (actualOldNativeTUniformConstant432 J step.J κmin w) hw.le
    (hwU.trans (min_le_left _ _)) hp
    (actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin)
    hAxes hr
  intro l i j
  exact actualOldNativeTUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
    w hw hwU p hp l i j

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTUniformOrderedDifference432
