import XuGap.EnergyDomain
import XuGap.LiftBand

/-!
# Continuation of every translated column, with all output energies
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

variable {m : ℕ} {C : ℝ} (T : LowerTransfer X m C)

theorem lift_summable (hc : 0 ≤ C) : Summable fun j : ℕ => C * (1/(1+(j:ℝ))^2) :=
  summable_of_sum_range_le (fun j => by positivity) (band_series hc)

theorem LowerTransfer.bound (f : TimeTest) (j : ℕ) (t : ℝ) :
    ‖T.part f j t‖ ≤ liftCost C m f * (1/(1+(j:ℝ))^2) :=
  (le_mul_of_one_le_left (norm_nonneg _) (by simp : 1 ≤ 1+(j:ℝ))).trans (T.moment f j t)

theorem LowerTransfer.summable (f : TimeTest) (t : ℝ) :
    Summable (fun j => T.part f j t) :=
  .of_norm_bounded (lift_summable (liftCost_nonneg T.nonneg m f)) (fun j => T.bound f j t)

def LowerTransfer.translate (f : TimeTest) (t : ℝ) := ∑' j, T.part f j t

theorem LowerTransfer.norm (f : TimeTest) (t : ℝ) :
    ‖T.translate f t‖ ≤ 2 * liftCost C m f := by
  have a := liftCost_nonneg T.nonneg m f
  refine le_of_tendsto (T.summable f t).hasSum.tendsto_sum_nat.norm ?_
  exact Eventually.of_forall fun n =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => T.bound f j t).trans (band_series a n))

end XuGap
