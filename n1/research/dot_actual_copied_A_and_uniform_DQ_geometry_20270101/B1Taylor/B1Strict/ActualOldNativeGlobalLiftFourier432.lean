import ActualOldNativePathTaylorDegreeDecomp432

/-! Global lifted physical kernel bound on original A0 and T.
There is no centered-cell premise: the complex phase pays the
true excess lift distance, retaining the original physical
Fourier exponential. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators Matrix.Norms.Elementwise

theorem actualOldNativeGlobalCellPhase432(step:ActualOrdinaryHistoryStep)(r:LiftVector)
    (w:ℝ)(hw:0≤w)(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias step.L):
    ‖actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r‖≤
      Real.exp ((w/(step.L:ℝ))*(∑i:Fin 4,|(r i:ℝ)|)):=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  unfold actualA0ComplexCellPhase432
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hRe: (Complex.I*(∑i,histAliasMomentum step.L p l i*(r i:ℂ))).re=
      ∑i:Fin 4,-(histAliasMomentum step.L p l i).im*(r i:ℝ):=by
    simp [Complex.mul_re,Complex.mul_im,Finset.sum_neg_distrib,Finset.sum_mul]
  rw [hRe,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have him:|(histAliasMomentum step.L p l i).im|≤w/(step.L:ℝ):=by
    rw [actualHistAliasImag432 step.L step.hL p l i,abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right (hp i).2.le hL.le
  calc
    _≤|-(histAliasMomentum step.L p l i).im*(r i:ℝ)|:=le_abs_self _
    _=|(histAliasMomentum step.L p l i).im| *|(r i:ℝ)|:=by rw [abs_mul,abs_neg]
    _≤_:=mul_le_mul_of_nonneg_right him (abs_nonneg _)

theorem actualOldNativeA0GlobalPhysicalFourier432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (r z:LiftVector)(a b:Fin 4):
    |actualPhysicalFourierCoefficient (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias (actualOldDiagonalHistory432 steps) step (fun i=>(q i:ℂ)) l) r) z a b|≤
      (Real.exp ((w/(step.L:ℝ))*(∑i:Fin 4,|(r i:ℝ)|))*actualOldNativeA0UniformConstant432 J step.J κmin w*
        (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ))*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let S:=actualOldDiagonalHistory432 steps
  let f:=fun p=>actualA0ComplexCellSymbol432 S step r p a b
  let B:=Real.exp ((w/(step.L:ℝ))*(∑i:Fin 4,|(r i:ℝ)|))
  let C:=actualOldNativeA0UniformConstant432 J step.J κmin w
  have hw:0<w:=hη.trans hηw
  have hC:0≤C:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hA':DifferentiableOn ℂ f (actualHistoryComplexBox432 w):=by
    intro p hp
    exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
        (actualOldNativeA0UniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
          w hw hwU p hp r) a)) b).differentiableAt.differentiableWithinAt
  have hS:ActualPhysicalScalarLocalSeam432 f w:=by
    intro p i hp hq
    unfold f
    rw [actualOldNativeA0UniformCellSeam432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w hw hwU r p i hp hq]
  have hbound:∀p∈actualHistoryComplexBox432 w,‖f p‖≤B*C*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ):=by
    intro p hp
    unfold f actualA0ComplexCellSymbol432
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    calc
      _≤∑l:HistAlias step.L,‖actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r *
        actualRegularA0Alias S step p l a b‖:=norm_sum_le _ _
      _≤∑l:HistAlias step.L,B*((C/(step.L:ℝ))*actualHistAliasWeight432 step.L step.J l):=by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul (actualOldNativeGlobalCellPhase432 step r w hw.le p hp l)
          (actualOldNativeA0UniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
            w hw hwU p hp l a b) (norm_nonneg _) (Real.exp_pos _).le
      _≤_:=by
        simp_rw [←mul_assoc]
        rw [←Finset.mul_sum]
        have hh:=mul_le_mul_of_nonneg_left (actualOldNativeHistAliasWeightLinearMass432 step.L step.J (by omega))
          (show 0≤B*(C/(step.L:ℝ)) by positivity)
        exact hh.trans_eq (by ring)
  have hh:=actualPhysicalScalarDecayFromBox432 f η w _ hη hηw
    (show 0≤B*C*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ) by positivity) hA' hS hbound z
  simpa only [f,actualOldNativeA0PhysicalCellRestrict432,actualPhysicalFourierCoefficient,
    actualPhysicalScalarComplexCoeff432,B,C] using hh

theorem actualOldNativeTGlobalPhysicalFourier432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (r z:LiftVector)(a b:HistTwo):
    |actualPhysicalFourierCoefficient (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularTAlias (actualOldDiagonalHistory432 steps) step (fun i=>(q i:ℂ)) l) r) z a b|≤
      (Real.exp ((w/(step.L:ℝ))*(∑i:Fin 4,|(r i:ℝ)|))*actualOldNativeTUniformConstant432 J step.J κmin w*
        (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)^2)*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let S:=actualOldDiagonalHistory432 steps
  let f:=fun p=>actualTComplexCellSymbol432 S step r p a b
  let B:=Real.exp ((w/(step.L:ℝ))*(∑i:Fin 4,|(r i:ℝ)|))
  let C:=actualOldNativeTUniformConstant432 J step.J κmin w
  have hw:0<w:=hη.trans hηw
  have hC:0≤C:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hA':DifferentiableOn ℂ f (actualHistoryComplexBox432 w):=by
    intro p hp
    exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
        (actualOldNativeTUniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
          w hw hwU p hp r) a)) b).differentiableAt.differentiableWithinAt
  have hS:ActualPhysicalScalarLocalSeam432 f w:=by
    intro p i hp hq
    unfold f
    rw [actualOldNativeTUniformCellSeam432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w hw hwU r p i hp hq]
  have hbound:∀p∈actualHistoryComplexBox432 w,‖f p‖≤B*C*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^2:=by
    intro p hp
    unfold f actualTComplexCellSymbol432
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    calc
      _≤∑l:HistAlias step.L,‖actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r *
        actualRegularTAlias S step p l a b‖:=norm_sum_le _ _
      _≤∑l:HistAlias step.L,B*((C/(step.L:ℝ)^2)*actualHistAliasWeight432 step.L step.J l):=by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul (actualOldNativeGlobalCellPhase432 step r w hw.le p hp l)
          (actualOldNativeTUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
            w hw hwU p hp l a b) (norm_nonneg _) (Real.exp_pos _).le
      _≤_:=by
        simp_rw [←mul_assoc]
        rw [←Finset.mul_sum]
        have hh:=mul_le_mul_of_nonneg_left (actualOldNativeHistAliasWeightLinearMass432 step.L step.J (by omega))
          (show 0≤B*(C/(step.L:ℝ)^2) by positivity)
        exact hh.trans_eq (by ring)
  have hh:=actualPhysicalScalarDecayFromBox432 f η w _ hη hηw
    (show 0≤B*C*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^2 by positivity) hA' hS hbound z
  simpa only [f,actualOldNativeTPhysicalCellRestrict432,actualPhysicalFourierCoefficient,
    actualPhysicalScalarComplexCoeff432,B,C] using hh

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0GlobalPhysicalFourier432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTGlobalPhysicalFourier432
