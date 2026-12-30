import XuGap.WardResolventSpeed
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation under any restricted finite link measure

At each fixed cutoff the derivative is dominated by one ordinary
positive density at a slightly larger shift. The bound depends on
the number of slots and is used only for differentiating.
-/

noncomputable section
open MeasureTheory Metric
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ) (μ : Measure (Config n)) [IsFiniteMeasure μ]

def localMass (x : ℝ) := ∫ U, density β m 1 (scale t x) U ∂μ

theorem differentiate (ht : 0 < t) (x : ℝ) :
    HasDerivAt (localMass β m t μ) (∫ U, speed β m (scale t x) U ∂μ) x := by
  let f := fun y => density (n := n) β m 1 (scale t y)
  let g := fun y => speed (n := n) β m (scale t y)
  let b := fun U : Config n => density β m 1 (scale t (x+1)) U * ((slotCount n:ℝ)/4)
  have hf (y : ℝ) : Continuous (f y) := density_continuous _ _ _ _
  have hb : Integrable b μ :=
    ((hf (x+1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _
  have hd : ∀ᵐ U ∂μ, ∀ y ∈ ball x 1, ‖g y U‖ ≤ b U := by
    refine Filter.Eventually.of_forall fun U y hy => ?_
    rw [mem_ball,Real.dist_eq] at hy
    exact speed_bound β m t ht U (by linarith [(abs_lt.mp hy).2] : y ≤ x+1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (x₀ := x) (bound := b) (μ := μ) (ε := 1)
    zero_lt_one (Filter.Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
    ((hf x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (speed_cont β m _ (scale_pos ht x)).aestronglyMeasurable hd hb
    (Filter.Eventually.of_forall fun U y _ => derivative β m t ht U y)).2

#print axioms XuGap.WardResolvent.localMass
#print axioms XuGap.WardResolvent.differentiate

end XuGap.WardResolvent
