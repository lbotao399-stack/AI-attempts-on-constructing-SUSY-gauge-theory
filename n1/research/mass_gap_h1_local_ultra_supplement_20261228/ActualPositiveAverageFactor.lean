import XuGap.NestedShell
import XuGap.CenterSum

/-!
# Positive-average factorization at a shrinking transfer scale

The actual positive average and test quotient share the very same finite
waves. No cyclic limiting vacuum or graph affiliation is used.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Momentum → Y} {E : ℝ}

/-- Both multipliers may be at moving scales while the two test shapes
stay fixed. The uniform wave bound, not total coefficient variation,
controls the two nested limits. -/
theorem TransferBand.double_read_at (T : TransferBand E A) (a : RegularBand A)
    (f d : 𝓢(Momentum,ℂ)) (τ s : ℝ) :
    Tendsto (fun n => T.waves.eval n (fun k => d (s⁻¹ • k) * f (τ⁻¹ • k)))
      atTop (𝓝 (shellRead d s (fun x => T.shift x (shellRead f τ A)))) := by
  have hc (k : Momentum) : Continuous fun x => offsetPhase k (shellShift s x) :=
    (offsetPhase_smooth k).continuous.comp (shellShift_cont s)
  have hi (k : Momentum) :
      Integrable (fun x => inverseKernel d x *
        (offsetPhase k (shellShift s x) * f (τ⁻¹ • k))) := by
    simp_rw [← mul_assoc]
    exact (phase_times (inverseKernel d).integrable (hc k)
      (fun _ => by simp [offsetPhase,Complex.norm_exp])).mul_const _
  have e := T.waves.test (inverseKernel d).integrable (fun k => (hc k).mul continuous_const) hi
    (fun n x => (T.modulated a f τ (shellShift s x)).2 n)
    (fun x => (T.modulated a f τ (shellShift s x)).1)
  simpa only [← mul_assoc,integral_mul_const,shellShift_phase] using e

theorem TransferBand.product_read_bound (T : TransferBand E A) (a : RegularBand A)
    (f d g : 𝓢(Momentum,ℂ)) (τ s : ℝ)
    (h : ∀ k : Momentum, ‖k‖ ≤ 4*E →
      d (s⁻¹ • k) * f (τ⁻¹ • k) = g (s⁻¹ • k)) :
    ‖shellRead g s A‖ ≤ shellCost d * ‖shellRead f τ A‖ := by
  have eq : shellRead d s (fun x => T.shift x (shellRead f τ A)) =
      shellRead g s A := by
    refine tendsto_nhds_unique (T.double_read_at a f d τ s) ((T.read g s).congr' ?_)
    filter_upwards with n
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun c : ℂ => c • T.waves.coeff n i) (h _ (T.size n i)).symm
  rw [← eq]
  apply shellRead_norm
  intro x
  exact (T.shift x).le_of_opNorm_le (T.norm x) _ |>.trans_eq (one_mul _)

/-- A fixed smooth quotient of the positive-average multiplier gives
the actual vanishing center lowpass. The norm cost is fixed even as the
two physical scales shrink, so no rate stronger than the positive
average itself is needed. -/
theorem TransferBand.center_zero_of_positive_average
    (T : TransferBand E A) (a : RegularBand A)
    (f d : 𝓢(Momentum,ℂ)) (c : ℝ)
    (h : ∀ k : Momentum, d k * f (c⁻¹ • k) = centerTest.test k)
    (ht : Tendsto (fun j => shellRead f (c * shrinkingTransfer E j) A) atTop (𝓝 0)) :
    Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer E j) A) atTop (𝓝 0) := by
  have hb (j : ℕ) :
      ‖shellRead centerTest.test (shrinkingTransfer E j) A‖ ≤
        shellCost d * ‖shellRead f (c * shrinkingTransfer E j) A‖ := by
    apply T.product_read_bound a f d centerTest.test
    intro k hk
    rw [mul_inv_rev, mul_comm ((shrinkingTransfer E j)⁻¹) (c⁻¹), ← smul_smul]
    exact h _
  apply squeeze_zero_norm' (Eventually.of_forall hb)
  simpa only [mul_zero, norm_zero] using ht.norm.const_mul (shellCost d)

#print axioms XuGap.TransferBand.double_read_at
#print axioms XuGap.TransferBand.product_read_bound
#print axioms XuGap.TransferBand.center_zero_of_positive_average

end XuGap
