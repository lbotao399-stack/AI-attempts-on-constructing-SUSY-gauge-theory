import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Multiplication after variation on integrable vector densities

The reference measure may depend on the fixed cutoff. It need not be a
probability measure. The multiplying function acts only on the output.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace E07.Review
variable {W V : Type*} [MeasurableSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {μ : Measure W} {g : W → ℂ} {C : ℝ}

def densityAction (μ : Measure W) (hg : Measurable g) (b : ∀ w, ‖g w‖ ≤ C) :
    Lp V 1 μ →L[ℂ] Lp V 1 μ :=
  let u := (memLp_top_of_bound hg.aestronglyMeasurable C
    (.of_forall b) : MemLp g ∞ μ).toLp g
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] V →L[ℂ] V).holderL μ ∞ 1 1 u

theorem densityAction_ae (hg : Measurable g) (b : ∀ w, ‖g w‖ ≤ C) (f : Lp V 1 μ) :
    (densityAction μ hg b f : W → V) =ᵐ[μ] (fun w => g w • f w) := by
  let hu : MemLp g ∞ μ := memLp_top_of_bound hg.aestronglyMeasurable C (.of_forall b)
  let B : ℂ →L[ℂ] V →L[ℂ] V := ContinuousLinearMap.lsmul ℂ ℂ
  have e : (densityAction μ hg b f : W → V) =ᵐ[μ] fun w => B (hu.toLp g w) (f w) :=
    B.coeFn_holder (hu.toLp g) f
  filter_upwards [e, hu.coeFn_toLp] with w ew hw
  rw [ew,hw]
  rfl

theorem densityAction_bound (μ : Measure W) (hg : Measurable g)
    (hC : 0 ≤ C) (b : ∀ w, ‖g w‖ ≤ C) :
    ‖densityAction (V := V) μ hg b‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [densityAction_ae hg b f] with w hw
  rw [hw,norm_smul]
  exact mul_le_mul_of_nonneg_right (b w) (norm_nonneg _)

#print axioms E07.Review.densityAction
#print axioms E07.Review.densityAction_ae
#print axioms E07.Review.densityAction_bound
end E07.Review
