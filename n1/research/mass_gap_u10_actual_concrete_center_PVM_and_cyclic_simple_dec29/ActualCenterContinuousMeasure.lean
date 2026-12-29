import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
noncomputable section
open Set MeasureTheory Topology
open scoped InnerProductSpace CompactlySupported
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
def actualCenterRealContinuous (f:C_c(X,ℝ)):C(X,ℂ):=
  ⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterRealContinuous_add (f g:C_c(X,ℝ)):
    actualCenterRealContinuous (f+g)=actualCenterRealContinuous f+actualCenterRealContinuous g:=by
  ext x
  simp [actualCenterRealContinuous]
omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterRealContinuous_smul (c:ℝ) (f:C_c(X,ℝ)):
    actualCenterRealContinuous (c•f)=(c:ℂ)•actualCenterRealContinuous f:=by
  ext x
  simp [actualCenterRealContinuous]
omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterRealContinuous_mul (f g:C_c(X,ℝ)):
    actualCenterRealContinuous (f*g)=actualCenterRealContinuous f*actualCenterRealContinuous g:=by
  ext x
  simp [actualCenterRealContinuous]
omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterRealContinuous_star (f:C_c(X,ℝ)):
    star (actualCenterRealContinuous f)=actualCenterRealContinuous f:=by
  ext x
  simp [actualCenterRealContinuous]
variable (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H))
def actualCenterPositiveFunctional (v:H):C_c(X,ℝ)→ₗ[ℝ]ℝ where
  toFun f:=(⟪v,T (actualCenterRealContinuous f) v⟫_ℂ).re
  map_add' f g:=by
    rw [actualCenterRealContinuous_add,map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' c f:=by
    rw [actualCenterRealContinuous_smul,map_smul,ContinuousLinearMap.smul_apply,inner_smul_right]
    simp
omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterPositiveFunctional_nonneg (v:H) (f:C_c(X,ℝ)) (hf:0≤f):
    0≤actualCenterPositiveFunctional T v f:=by
  let g:C_c(X,ℝ):=⟨⟨fun x=>Real.sqrt (f x),Real.continuous_sqrt.comp f.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  have he:g*g=f:=by ext x; change Real.sqrt (f x)*Real.sqrt (f x)=f x; exact Real.mul_self_sqrt (hf x)
  change 0≤(⟪v,T (actualCenterRealContinuous f) v⟫_ℂ).re
  rw [←he,actualCenterRealContinuous_mul,map_mul,ContinuousLinearMap.mul_apply]
  have hstar:star (T (actualCenterRealContinuous g))=T (actualCenterRealContinuous g):=by
    rw [←map_star,actualCenterRealContinuous_star]
  rw [ContinuousLinearMap.star_eq_adjoint] at hstar
  rw [←hstar,ContinuousLinearMap.adjoint_inner_right,hstar]
  exact inner_self_nonneg (𝕜:=ℂ) (x:=T (actualCenterRealContinuous g) v)
def actualCenterScalarMeasure (v:H):Measure X:=
  RealRMK.rieszMeasure (actualCenterPositiveFunctional_nonneg T v)
theorem actualCenterScalarMeasure_read (v:H) (f:C_c(X,ℝ)):
    (∫ x,f x ∂actualCenterScalarMeasure T v)=(⟪v,T (actualCenterRealContinuous f) v⟫_ℂ).re:=
  RealRMK.integral_rieszMeasure _ f
#print axioms XuGap.actualCenterPositiveFunctional_nonneg
#print axioms XuGap.actualCenterScalarMeasure_read
end XuGap
