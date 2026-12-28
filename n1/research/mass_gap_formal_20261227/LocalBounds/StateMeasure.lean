import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A regular scalar measure for a vector state

The compact Hausdorff space need not be metrizable. Positivity of the
real expectation follows by factoring a nonnegative function as g* g.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open CompactlySupported

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X]

def Compose.realLift (f : C_c(X,ℝ)) : C(X,ℂ) :=
  ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩

open Compose
variable (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)

def Compose.realState : C_c(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪v,ρ (realLift f) v⟫_ℂ).re
  map_add' f g := by
    have h : realLift (f+g) = realLift f + realLift g := by
      ext x
      exact Complex.ofReal_add _ _
    rw [h,map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' c f := by
    have h : realLift (c • f) = (c:ℂ) • realLift f := by
      ext x
      exact Complex.ofReal_mul _ _
    rw [h,map_smul,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    rfl

theorem Compose.state_positive (f : C_c(X,ℝ)) (hf : 0 ≤ f) : 0 ≤ realState ρ v f := by
  let g : C(X,ℂ) := ⟨fun x => (Real.sqrt (f x):ℂ),
    Complex.continuous_ofReal.comp f.continuous.sqrt⟩
  have eq : realLift f = star g * g := by
    apply ContinuousMap.ext
    intro x
    change (f x : ℂ) = star (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ)
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt (hf x)]
  change 0 ≤ (⟪v,ρ (realLift f) v⟫_ℂ).re
  rw [eq,map_mul,map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := ρ g v)

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

def Compose.stateMeasure : Measure X :=
  RealRMK.rieszMeasure (state_positive ρ v)

theorem Compose.state_regular : (stateMeasure ρ v).Regular := by
  unfold stateMeasure RealRMK.rieszMeasure
  infer_instance

attribute [local instance] state_regular

theorem Compose.state_finite : IsFiniteMeasure (stateMeasure ρ v) := by
  infer_instance

theorem Compose.state_real_integral (f : C_c(X,ℝ)) :
    (∫ x, realLift f x ∂stateMeasure ρ v) = ⟪v,ρ (realLift f) v⟫_ℂ := by
  have h : star (realLift f) = realLift f := by
    apply ContinuousMap.ext
    intro x
    exact Complex.conj_ofReal _
  change (∫ x, (f x:ℂ) ∂RealRMK.rieszMeasure (state_positive ρ v)) = _
  rw [integral_complex_ofReal,RealRMK.integral_rieszMeasure]
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,h]

theorem Compose.state_integral (f : C(X,ℂ)) :
    (∫ x, f x ∂stateMeasure ρ v) = ⟪v,ρ f v⟫_ℂ := by
  let a : C_c(X,ℝ) := ⟨⟨fun x => (f x).re,Complex.continuous_re.comp f.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  let b : C_c(X,ℝ) := ⟨⟨fun x => (f x).im,Complex.continuous_im.comp f.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  have e : f = realLift a + Complex.I • realLift b := by
    apply ContinuousMap.ext
    intro x
    change f x = ((f x).re:ℂ) + Complex.I * ((f x).im:ℂ)
    rw [mul_comm,Complex.re_add_im]
  have h (g : C(X,ℂ)) : Integrable g (stateMeasure ρ v) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [e,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    inner_add_right,inner_smul_right,← state_real_integral,← state_real_integral]
  change (∫ x, realLift a x + Complex.I * realLift b x ∂stateMeasure ρ v) = _
  rw [integral_add (h _) ((h (realLift b)).const_mul _),integral_const_mul]

theorem Compose.state_inner (f g : C(X,ℂ)) :
    ⟪ρ f v,ρ g v⟫_ℂ = ∫ x, ⟪f x,g x⟫_ℂ ∂stateMeasure ρ v := by
  have h := state_integral ρ v (star f * g)
  rw [map_mul,map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.mul_apply,ContinuousMap.star_apply,RCLike.inner_apply]
  exact mul_comm _ _

#print axioms XuGap.Compose.state_positive
#print axioms XuGap.Compose.state_regular
#print axioms XuGap.Compose.state_finite
#print axioms XuGap.Compose.state_real_integral
#print axioms XuGap.Compose.state_integral
#print axioms XuGap.Compose.state_inner
end XuGap
