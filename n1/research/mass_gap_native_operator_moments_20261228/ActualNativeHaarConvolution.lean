import Mathlib.Analysis.Fourier.AddCircleMulti
namespace XuGap.ActualNativeHaarConvolution
noncomputable section
open MeasureTheory UnitAddTorus
open scoped BigOperators
abbrev Torus:=UnitAddTorus (Fin 4)
abbrev Index:=Fin 4→ℤ
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def coeffLinear (n:Index):C(Torus,ℂ)→ₗ[ℂ]ℂ where
  toFun f:=mFourierCoeff f n
  map_add' f g:=by
    unfold mFourierCoeff
    simp only [ContinuousMap.add_apply,smul_add]
    rw [integral_add]
    · exact ((mFourier (-n))*f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ((mFourier (-n))*g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  map_smul' c f:=by
    unfold mFourierCoeff
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [RingHom.id_apply]
    ring

theorem coeff_norm (f:C(Torus,ℂ)) (n:Index):‖mFourierCoeff f n‖≤‖f‖:=by
  unfold mFourierCoeff
  change ‖∫ t:Torus,mFourier (-n) t • f t ∂Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle)‖≤_
  suffices h:∀ᵐ x:Torus ∂(Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle)),‖mFourier (-n) x • f x‖≤‖f‖ by
    simpa using norm_integral_le_of_norm_le_const h
  filter_upwards [] with x
  rw [norm_smul]
  have h:‖mFourier (-n) x‖≤1:=((mFourier (-n)).norm_coe_le_norm x).trans_eq (mFourier_norm)
  exact (mul_le_mul h (f.norm_coe_le_norm x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def coeffCLM (n:Index):C(Torus,ℂ)→L[ℂ]ℂ:=
  (coeffLinear n).mkContinuous 1 (fun f=>by simpa [coeffLinear] using coeff_norm f n)

theorem coeffCLM_apply (n:Index) (f:C(Torus,ℂ)):
    coeffCLM n f=mFourierCoeff f n:=rfl

theorem coeff_shift (f:C(Torus,ℂ)) (m r:Index):
    mFourierCoeff ((mFourier r)*f) m=mFourierCoeff f (m-r):=by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [ContinuousMap.mul_apply,smul_eq_mul]
  rw [←mul_assoc,←mFourier_add,show -m+r=-(m-r) by abel]

/-- Actual Haar convolution identity from the genuine absolutely
summable coefficients of one factor, before any native periodization. -/
theorem coeff_mul (f g:C(Torus,ℂ)) (m:Index)
    (hf:Summable (fun n:Index=>‖mFourierCoeff f n‖)):
    HasSum (fun r:Index=>mFourierCoeff f r * mFourierCoeff g (m-r)) (mFourierCoeff (f*g) m):=by
  have h:=hasSum_mFourier_series_of_summable (Summable.of_norm hf)
  let T:C(Torus,ℂ)→L[ℂ]ℂ:=(coeffCLM m).comp ((ContinuousLinearMap.mul ℂ C(Torus,ℂ)).flip g)
  have hh:=T.hasSum h
  convert hh using 1
  · funext r
    unfold T
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.flip_apply,coeffCLM_apply]
    change _=mFourierCoeff ((mFourierCoeff f r • mFourier r)*g) m
    rw [smul_mul_assoc]
    change mFourierCoeff f r * mFourierCoeff g (m-r)=coeffCLM m (mFourierCoeff f r • (mFourier r*g))
    rw [map_smul,coeffCLM_apply,coeff_shift,smul_eq_mul]

#print axioms XuGap.ActualNativeHaarConvolution.coeffLinear
#print axioms XuGap.ActualNativeHaarConvolution.coeff_norm
#print axioms XuGap.ActualNativeHaarConvolution.coeffCLM_apply
#print axioms XuGap.ActualNativeHaarConvolution.coeff_shift
#print axioms XuGap.ActualNativeHaarConvolution.coeff_mul
end
end XuGap.ActualNativeHaarConvolution
