import XuGap.OriginalNativeBondLocalFloor944

/-! Exact native real compact directional mgf: rotate the actual
SU2 Haar integration before estimating the partition. No Gaussian
or radial approximation. -/
namespace XuGap
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental traceReal gaugeHaar)
set_option maxHeartbeats 1500000

def originalNativeCos944 (u:SU2):ℝ:=traceReal (fundamental u)/2

theorem originalNativeCosPrice944 (u:SU2):
    originalNativeBondPrice944 u=1-originalNativeCos944 u:=rfl

theorem originalNativeZMono944 (y h:ℝ) (hle:y≤h):
    originalNativeBondZ944 h≤originalNativeBondZ944 y:=by
  have hi(z:ℝ):Integrable (originalNativeBondRaw944 z) gaugeHaar:=
    (originalNativeBondRawContinuous944 z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_mono (hi h) (hi y) (fun u=>Real.exp_le_exp.mpr (by
    have e:=mul_le_mul_of_nonneg_right hle (originalNativeBondPriceNonnegative944 u)
    linarith : -h*originalNativeBondPrice944 u≤ -y*originalNativeBondPrice944 u))

theorem originalNativeCosTilt944 (y t h:ℝ) (J D u:SU2)
    (hD:(h:ℂ)•fundamental D=(y:ℂ)•(1:Matrix (Fin 2) (Fin 2) ℂ)+(t:ℂ)•fundamental J):
    h*originalNativeCos944 (D*u)=y*originalNativeCos944 u+t*originalNativeCos944 (J*u):=by
  have e:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>(Matrix.trace (A*fundamental u)).re) hD
  dsimp only at e
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul] at e
  simp only [smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  change h*(Matrix.trace (fundamental D*fundamental u)).re=
    y*(Matrix.trace (fundamental u)).re+t*(Matrix.trace (fundamental J*fundamental u)).re at e
  unfold originalNativeCos944 traceReal
  change h*((Matrix.trace (fundamental D*fundamental u)).re/2)=
    y*((Matrix.trace (fundamental u)).re/2)+t*((Matrix.trace (fundamental J*fundamental u)).re/2)
  linarith

theorem originalNativeDirectionalExact944 (y t h:ℝ) (J D:SU2)
    (hD:(h:ℂ)•fundamental D=(y:ℂ)•(1:Matrix (Fin 2) (Fin 2) ℂ)+(t:ℂ)•fundamental J):
    (∫ u:SU2,Real.exp (t*originalNativeCos944 (J*u))*originalNativeBondDensity944 y 1 u ∂gaugeHaar)=
      Real.exp (h-y)*originalNativeBondZ944 h/originalNativeBondZ944 y:=by
  have he(u:SU2):Real.exp (t*originalNativeCos944 (J*u))*originalNativeBondDensity944 y 1 u=
      (Real.exp (h-y)/originalNativeBondZ944 y)*originalNativeBondRaw944 h (D*u):=by
    unfold originalNativeBondDensity944 originalNativeBondRaw944
    simp only [inv_one,mul_one,originalNativeCosPrice944]
    have e:=originalNativeCosTilt944 y t h J D u hD
    rw [←mul_div_assoc,←Real.exp_add,div_mul_eq_mul_div,←Real.exp_add]
    congr 2
    linarith
  simp_rw [he]
  rw [integral_const_mul,integral_mul_left_eq_self]
  unfold originalNativeBondZ944
  ring

theorem originalNativeDirectionalMgf944 (y t:ℝ) (hy:0<y) (J D:SU2)
    (hD:((Real.sqrt (y^2+t^2)):ℂ)•fundamental D=
      (y:ℂ)•(1:Matrix (Fin 2) (Fin 2) ℂ)+(t:ℂ)•fundamental J):
    (∫ u:SU2,Real.exp (t*originalNativeCos944 (J*u))*originalNativeBondDensity944 y 1 u ∂gaugeHaar)≤
      Real.exp (t^2/(2*y)):=by
  let h:=Real.sqrt (y^2+t^2)
  have hh:0≤h:=Real.sqrt_nonneg _
  have hsq:h^2=y^2+t^2:=Real.sq_sqrt (by positivity)
  have hle:y≤h:=by nlinarith [sq_nonneg (h-y)]
  have hbound:h-y≤t^2/(2*y):=by
    apply (le_div_iff₀ (by positivity:0<2*y)).mpr
    nlinarith [sq_nonneg (h-y)]
  have hz:=originalNativeBondZPositive944 y hy.le
  rw [originalNativeDirectionalExact944 y t h J D hD]
  calc
    _≤Real.exp (h-y)*originalNativeBondZ944 y/originalNativeBondZ944 y:=
       div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (originalNativeZMono944 y h hle) (Real.exp_nonneg _)) hz.le
    _=Real.exp (h-y):=by field_simp [hz.ne']
    _≤_:=Real.exp_le_exp.mpr hbound

#print axioms originalNativeCosTilt944
#print axioms originalNativeZMono944
#print axioms originalNativeDirectionalExact944
#print axioms originalNativeDirectionalMgf944
end
end XuGap
