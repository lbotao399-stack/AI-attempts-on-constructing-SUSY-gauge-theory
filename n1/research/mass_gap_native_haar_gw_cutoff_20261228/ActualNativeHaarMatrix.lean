import XuGap.ActualNativeHaarConvolution
namespace XuGap.ActualNativeHaarMatrix
noncomputable section
open UnitAddTorus MeasureTheory
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open scoped BigOperators
open XuGap.ActualNativeHaarConvolution

abbrev Mat:=Fin 4→Fin 4→C(Torus,ℂ)
def matrixMul (A B:Mat):Mat:=fun i j=>∑ l:Fin 4,A i l*B l j

theorem matrix_coeff_mul (A B:Mat) (i j:Fin 4) (n:Index)
    (hA:∀ i l, Summable (fun r:Index=>‖mFourierCoeff (A i l) r‖)):
    HasSum (fun r:Index=>∑ l:Fin 4,mFourierCoeff (A i l) r*
      mFourierCoeff (B l j) (n-r)) (mFourierCoeff (matrixMul A B i j) n):=by
  classical
  have h:=hasSum_sum (s:=Finset.univ) (f:=fun l:Fin 4=>fun r:Index=>
    mFourierCoeff (A i l) r*mFourierCoeff (B l j) (n-r))
    (fun l _=>coeff_mul (A i l) (B l j) n (hA i l))
  convert h using 1
  unfold matrixMul
  change coeffCLM n (∑ l:Fin 4,A i l*B l j)=_
  rw [map_sum]
  rfl

/-- An actual coefficient matrix of a pointwise involution has the
delta convolution identity. Its Fourier coefficients are not fitted. -/
theorem matrix_involution_coeff (A:Mat)
    (hA:∀ i l, Summable (fun r:Index=>‖mFourierCoeff (A i l) r‖))
    (hSq:∀ i j, matrixMul A A i j=if i=j then 1 else 0)
    (i j:Fin 4) (n:Index):
    HasSum (fun r:Index=>∑ l:Fin 4,mFourierCoeff (A i l) r*
      mFourierCoeff (A l j) (n-r))
      (mFourierCoeff (if i=j then (1:C(Torus,ℂ)) else 0) n):=by
  by_cases h:i=j
  · simpa [hSq,h] using matrix_coeff_mul A A i j n hA
  · simpa [hSq,h] using matrix_coeff_mul A A i j n hA

theorem coeff_one (n:Index):mFourierCoeff (fun _:Torus=>(1:ℂ)) n=if n=0 then 1 else 0:=by
  have h:=orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin 4)) n 0
  simpa only [ContinuousMap.inner_toLp,←mFourier_neg,←mFourier_add,add_zero,mFourier_zero,
    ContinuousMap.one_apply,mFourierCoeff,smul_eq_mul,mul_one,one_mul] using h

theorem matrix_involution_delta (A:Mat)
    (hA:∀ i l, Summable (fun r:Index=>‖mFourierCoeff (A i l) r‖))
    (hSq:∀ i j, matrixMul A A i j=if i=j then 1 else 0)
    (i j:Fin 4) (n:Index):
    HasSum (fun r:Index=>∑ l:Fin 4,mFourierCoeff (A i l) r*
      mFourierCoeff (A l j) (n-r)) (if n=0 ∧ i=j then 1 else 0):=by
  have h:=matrix_involution_coeff A hA hSq i j n
  by_cases hi:i=j
  · simp only [if_pos hi] at h
    change HasSum _ (mFourierCoeff (fun _:Torus=>(1:ℂ)) n) at h
    rw [coeff_one] at h
    simpa [hi] using h
  · simpa [hi,mFourierCoeff] using h

#print axioms XuGap.ActualNativeHaarMatrix.coeff_one
#print axioms XuGap.ActualNativeHaarMatrix.matrix_involution_delta
#print axioms XuGap.ActualNativeHaarMatrix.matrix_coeff_mul
#print axioms XuGap.ActualNativeHaarMatrix.matrix_involution_coeff
end
end XuGap.ActualNativeHaarMatrix
