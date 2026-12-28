import XuGap.ActualTestShift
import XuGap.TimeDilation
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open Filter Topology MeasureTheory
open scoped SchwartzMap
namespace XuGap

def actualLineConvolution (v : Momentum) (u : 𝓢(ℝ,ℂ)) (f : 𝓢(Momentum,ℂ)) (x : Momentum) : ℂ :=
  ∫ t : ℝ, u t * f (x-t • v)

theorem actualLineConvolution_jointIntegrable (v : Momentum) (u : 𝓢(ℝ,ℂ)) (f : 𝓢(Momentum,ℂ)) :
    Integrable (fun z : ℝ × Momentum => u z.1 * f (z.2-z.1 • v)) (volume.prod volume) := by
  apply (integrable_prod_iff ((by fun_prop : Continuous (fun z : ℝ × Momentum => u z.1*f (z.2-z.1 • v))).aestronglyMeasurable)).2
  constructor
  · refine Filter.Eventually.of_forall fun t => ?_
    change Integrable (fun x : Momentum => u t * f (x-t • v)) volume
    exact (f.integrable.comp_sub_right (t • v)).const_mul (u t)
  · have h : (fun t : ℝ => ∫ x : Momentum, ‖u t * f (x-t • v)‖) =
      fun t => ‖u t‖ * ∫ x : Momentum, ‖f x‖ := by
      funext t
      simp only [norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x : Momentum => ‖f x‖)]
    change Integrable (fun t : ℝ => ∫ x : Momentum, ‖u t * f (x-t • v)‖) volume
    rw [h]
    exact u.integrable.norm.mul_const _

theorem actualLineConvolution_integrable (v : Momentum) (u : 𝓢(ℝ,ℂ)) (f : 𝓢(Momentum,ℂ)) :
    Integrable (actualLineConvolution v u f) :=
  (actualLineConvolution_jointIntegrable v u f).swap.integral_prod_left

theorem actualLineConvolution_continuous (v : Momentum) (u : 𝓢(ℝ,ℂ)) (f : 𝓢(Momentum,ℂ)) :
    Continuous (actualLineConvolution v u f) := by
  apply continuous_iff_continuousAt.2
  intro x
  unfold actualLineConvolution
  apply continuousAt_of_dominated (bound:=fun t => ‖u t‖ * SchwartzMap.seminorm ℂ 0 0 f)
  · exact Filter.Eventually.of_forall fun z => (by fun_prop : Continuous (fun t : ℝ => u t*f (z-t • v))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f _) (norm_nonneg _)
  · exact u.integrable.norm.mul_const _
  · exact Filter.Eventually.of_forall fun t => (by fun_prop : Continuous (fun z : Momentum => u t*f (z-t • v))).continuousAt

theorem actualLineConvolution_zero (v : Momentum) (u : 𝓢(ℝ,ℂ)) (f : 𝓢(Momentum,ℂ))
    (P : Momentum →L[ℝ] Momentum) (hP : P v=0) (K : Set Momentum)
    (hf : ∀ x, P x∉K → f x=0) (x : Momentum) (hx : P x∉K) :
    actualLineConvolution v u f x=0 := by
  unfold actualLineConvolution
  have h : (fun t : ℝ => u t*f (x-t • v))=0 := by
    funext t
    rw [hf]
    · simp
    · simpa [map_sub,map_smul,hP] using hx
  rw [h]
  exact integral_zero _ _
#print axioms XuGap.actualLineConvolution_jointIntegrable
#print axioms XuGap.actualLineConvolution_integrable
#print axioms XuGap.actualLineConvolution_continuous
#print axioms XuGap.actualLineConvolution_zero
end XuGap
