import ActualFrameExpFirstTangent432
import ActualOldNormalizedConnectorGauge432
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual normalized quaternion mean preserves its genuine flat
Lie tangent; no unconstrained scalar normalization derivative. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem actualOldFrameLieDiagonalRealZero432(v:Fin 3→ℝ)(i:Fin 2):
    (actualFrameLie v i i).re=0:=by
  fin_cases i <;> simp [actualFrameLie,Fin.sum_univ_three,
    Matrix.smul_apply,colorBasis,Complex.real_smul,smul_eq_mul,Complex.mul_re]

theorem actualOldFlatMeanRadiusTangent432(F:ℝ→Mat2)(v:Fin 3→ℝ)
    (h0:F 0=1)(h:∀i j,HasDerivAt (fun t=>F t i j) (actualFrameLie v i j) 0):
    HasDerivAt (fun t=>(Matrix.trace (star (F t)*F t)).re/2) 0 0:=by
  have hRe (i j:Fin 2):HasDerivAt (fun t=>(F t i j).re)
      (actualFrameLie v i j).re 0:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h i j)
  have hIm (i j:Fin 2):HasDerivAt (fun t=>(F t i j).im)
      (actualFrameLie v i j).im 0:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h i j)
  have he : (fun t=>(Matrix.trace (star (F t)*F t)).re/2)=
      (fun t=>(∑i:Fin 2,∑j:Fin 2,((F t j i).re^2+(F t j i).im^2))/2) :=by
    funext t
    simp [Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]

  rw [he]
  have hv:HasDerivAt (fun t:ℝ=>∑i:Fin 2,∑j:Fin 2,
    ((F t j i).re^2+(F t j i).im^2))
    (∑i:Fin 2,∑j:Fin 2,
      (2*(F 0 j i).re*(actualFrameLie v j i).re+2*(F 0 j i).im*(actualFrameLie v j i).im)) 0:=by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    have hprod:=((hRe j i).pow 2).add ((hIm j i).pow 2)
    have heq : ((fun t=>(F t j i).re)^2+(fun t=>(F t j i).im)^2)=
        (fun t=>(F t j i).re^2+(F t j i).im^2):=rfl
    rw [heq] at hprod
    simpa [pow_one] using hprod
  have hz:(∑i:Fin 2,∑j:Fin 2,
      (2*(F 0 j i).re*(actualFrameLie v j i).re+
       2*(F 0 j i).im*(actualFrameLie v j i).im))=0:=by
    rw [h0]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hji:j=i
    · subst j
      simp [actualOldFrameLieDiagonalRealZero432]
    · simp [Matrix.one_apply,hji]
  rw [hz] at hv
  simpa using hv.div_const 2

theorem actualOldFlatMeanNormalizationTangent432(F:ℝ→Mat2)(v:Fin 3→ℝ)
    (h0:F 0=1)(h:∀i j,HasDerivAt (fun t=>F t i j) (actualFrameLie v i j) 0)(i j:Fin 2):
    HasDerivAt (fun t=>actualFirstProtectedNormalizedMean432 (F t) i j)
      (actualFrameLie v i j) 0:=by
  let r:=fun t=>(Matrix.trace (star (F t)*F t)).re/2
  have hr:r 0=1:=by simp [r,h0,Matrix.trace,Fin.sum_univ_two]
  have hd:HasDerivAt r 0 0:=actualOldFlatMeanRadiusTangent432 F v h0 h
  have hs:HasDerivAt (fun t=>Real.sqrt (r t)) 0 0:=by
    have hh:=hd.sqrt (by rw [hr]; norm_num)
    simpa using hh
  have hc:HasDerivAt (fun t:ℝ=>(Real.sqrt (r t):ℂ)) 0 0:=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hs
  have hi:=hc.inv (by rw [hr];simp)
  have hz: (Real.sqrt (r 0):ℂ)=1:=by rw [hr];simp
  have hh:=hi.mul (h i j)
  have heq : ((fun t:ℝ=>(Real.sqrt (r t):ℂ))⁻¹ * fun t=>F t i j)=
      (fun t=>actualFirstProtectedNormalizedMean432 (F t) i j):=rfl
  rw [heq] at hh
  simpa [hz] using hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFlatMeanNormalizationTangent432
