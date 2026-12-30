import XuGap.WardImbalanceProbe

/-!
# Integrate the kernel on the massive law, retaining the original denominator
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem row_int (n i : ℕ) (t a : ℝ) :
    Integrable (fun U => ∑ j ∈ Finset.range n,
      line (tone t i j) a (indexValue r U)) (law r m) :=
  integrable_finset_sum _ (fun j _ => line_int r m hm (tone t i j) a)

theorem mean_kernel (n : ℕ) (t a : ℝ) :
    (∫ U, kernel n t a (indexValue r U) ∂law r m) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, project r m (tone t i j) a := by
  unfold kernel
  rw [integral_finset_sum _ (fun i _ => row_int r m hm n i t a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => line_int r m hm (tone t i j) a)]
  rfl

theorem mean_spot (n : ℕ) (t : ℝ) (a : ℤ) :
    (n:ℝ)^2 * atom r m a ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, project r m (tone t i j) a := by
  rw [← mean_kernel r m hm,atom,← integral_const_mul]
  have hk : Integrable (fun U => kernel n t a (indexValue r U)) (law r m) :=
    integrable_finset_sum _ (fun i _ => row_int r m hm n i t a)
  exact integral_mono ((spot_int r m hm a).const_mul _) hk (fun _ => kernel_spot _ _ _ _)

#print axioms XuGap.WardImbalance.row_int
#print axioms XuGap.WardImbalance.mean_kernel
#print axioms XuGap.WardImbalance.mean_spot

end XuGap.WardImbalance
