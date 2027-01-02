import ActualOldNativeBareCutGaugeHT432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

def actualOldNativeBareFiberGauge432(g:Site n→SU2)(x:Site n):
    Matrix ActualOldNativeBareFiber432 ActualOldNativeBareFiber432 ℂ:=
  actualOldNativeBareSiteBlock432 (groupMatrix n 4 g) x x

theorem actualOldNativeBareFiberGaugeOutside432(g:Site n→SU2)(x y:Site n)(h:x≠y):
    actualOldNativeBareSiteBlock432 (groupMatrix n 4 g) x y=0:=by
  ext i j
  simp [actualOldNativeBareSiteBlock432,groupMatrix_apply,h]

theorem actualOldNativeBareFiberGaugeLeft432(g:Site n→SU2)(A:Op n)(x y:Site n):
    actualOldNativeBareSiteBlock432 (groupMatrix n 4 g*A) x y=
      actualOldNativeBareFiberGauge432 g x*actualOldNativeBareSiteBlock432 A x y:=by
  rw [actualOldNativeBareSiteBlockMul432,Finset.sum_eq_single x]
  · rfl
  · intro z _ hz
    rw [actualOldNativeBareFiberGaugeOutside432 g x z (Ne.symm hz),zero_mul]
  · simp
theorem actualOldNativeBareFiberGaugeRight432(g:Site n→SU2)(A:Op n)(x y:Site n):
    actualOldNativeBareSiteBlock432 (A*groupMatrix n 4 g) x y=
      actualOldNativeBareSiteBlock432 A x y*actualOldNativeBareFiberGauge432 g y:=by
  rw [actualOldNativeBareSiteBlockMul432,Finset.sum_eq_single y]
  · rfl
  · intro z _ hz
    rw [actualOldNativeBareFiberGaugeOutside432 g z y hz,mul_zero]
  · simp

theorem actualOldNativeBareFiberGaugeInverse432(g:Site n→SU2)(x:Site n):
    actualOldNativeBareFiberGauge432 (fun y=>(g y)⁻¹) x=
      (actualOldNativeBareFiberGauge432 g x)ᴴ:=by
  unfold actualOldNativeBareFiberGauge432
  rw [groupMatrix_inv_star]
  ext i j
  rfl

theorem actualOldNativeBareFiberGaugeUnitaryL432(g:Site n→SU2)(x:Site n):
    (actualOldNativeBareFiberGauge432 g x)ᴴ*actualOldNativeBareFiberGauge432 g x=1:=by
  rw [←actualOldNativeBareFiberGaugeInverse432,←show actualOldNativeBareSiteBlock432
      (groupMatrix n 4 (fun y=>(g y)⁻¹)*groupMatrix n 4 g) x x=
        actualOldNativeBareFiberGauge432 (fun y=>(g y)⁻¹) x*actualOldNativeBareFiberGauge432 g x
      from actualOldNativeBareFiberGaugeLeft432 _ _ x x,groupMatrix_inv_mul]
  ext i j
  simp [actualOldNativeBareSiteBlock432,Matrix.one_apply]
theorem actualOldNativeBareFiberGaugeUnitaryR432(g:Site n→SU2)(x:Site n):
    actualOldNativeBareFiberGauge432 g x*(actualOldNativeBareFiberGauge432 g x)ᴴ=1:=by
  rw [←actualOldNativeBareFiberGaugeInverse432,←show actualOldNativeBareSiteBlock432
      (groupMatrix n 4 g*groupMatrix n 4 (fun y=>(g y)⁻¹)) x x=
        actualOldNativeBareFiberGauge432 g x*actualOldNativeBareFiberGauge432 (fun y=>(g y)⁻¹) x
      from actualOldNativeBareFiberGaugeLeft432 _ _ x x,groupMatrix_mul_inv]
  ext i j
  simp [actualOldNativeBareSiteBlock432,Matrix.one_apply]

theorem actualOldNativeBareFiberGaugeConj432(g:Site n→SU2)(A:Op n)(x y:Site n):
    actualOldNativeBareSiteBlock432 (physicalGaugeConj n g A) x y=
      actualOldNativeBareFiberGauge432 g x*actualOldNativeBareSiteBlock432 A x y*
        (actualOldNativeBareFiberGauge432 g y)ᴴ:=by
  unfold physicalGaugeConj
  rw [gaugeConj_apply,actualOldNativeBareFiberGaugeRight432,actualOldNativeBareFiberGaugeLeft432,
    actualOldNativeBareFiberGaugeInverse432]

theorem actualOldNativeBareSiteHSsqTrace432(A:Op n)(x y:Site n):
    actualOldNativeBareSiteBlockHSsq432 A x y=
      ((actualOldNativeBareSiteBlock432 A x y)ᴴ*actualOldNativeBareSiteBlock432 A x y).trace.re:=by
  unfold actualOldNativeBareSiteBlockHSsq432 Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ‖A (x,j.1,j.2) (y,i.1,i.2)‖^2=(star (A (x,j.1,j.2) (y,i.1,i.2))*A (x,j.1,j.2) (y,i.1,i.2)).re
  rw [Complex.sq_norm]
  simpa only [Complex.ofReal_re,Complex.star_def] using congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z:=A (x,j.1,j.2) (y,i.1,i.2)))

theorem actualOldNativeBareSiteHSsqGauge432(g:Site n→SU2)(A:Op n)(x y:Site n):
    actualOldNativeBareSiteBlockHSsq432 (physicalGaugeConj n g A) x y=
      actualOldNativeBareSiteBlockHSsq432 A x y:=by
  rw [actualOldNativeBareSiteHSsqTrace432,actualOldNativeBareSiteHSsqTrace432,actualOldNativeBareFiberGaugeConj432]
  let X:=actualOldNativeBareFiberGauge432 g x
  let Y:=actualOldNativeBareFiberGauge432 g y
  let M:=actualOldNativeBareSiteBlock432 A x y
  change (((X*M*Yᴴ)ᴴ)*(X*M*Yᴴ)).trace.re=(Mᴴ*M).trace.re
  have hx:Xᴴ*X=1:=actualOldNativeBareFiberGaugeUnitaryL432 g x
  have hy:Yᴴ*Y=1:=actualOldNativeBareFiberGaugeUnitaryL432 g y
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul]
  have he:(Y*(Mᴴ*Xᴴ))*(X*M*Yᴴ)=Y*(Mᴴ*M)*Yᴴ:=by
    calc
      _=Y*(Mᴴ*(Xᴴ*X)*M)*Yᴴ:=by simp only [mul_assoc]
      _=_:=by rw [hx,mul_one]
  rw [he,Matrix.trace_mul_comm,←mul_assoc,hy,one_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareFiberGaugeConj432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareSiteHSsqGauge432
