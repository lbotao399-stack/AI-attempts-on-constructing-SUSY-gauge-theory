import D4Bridge.RingInverse

/-! Both multipliers are evaluated at exactly the same positive radius.
The bound is on translates of the first measured operator, so there is
no bound on the total variation of the approximating waves. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Momentum → Y} {E : ℝ} (T : TransferBand E A)

include T in
theorem same_radius (a : RegularBand A) (f g : 𝓢(Momentum,ℂ)) (s : ℝ) :
    Tendsto (fun n => T.waves.eval n (fun k => g (s⁻¹ • k) * f (s⁻¹ • k)))
      atTop (𝓝 (shellRead g s (fun x => T.shift x (shellRead f s A)))) := by
  have hc (k : Momentum) : Continuous fun x => offsetPhase k (shellShift s x) :=
    (offsetPhase_smooth k).continuous.comp (shellShift_cont s)
  have hi (k : Momentum) :
      Integrable (fun x => inverseKernel g x * (offsetPhase k (shellShift s x) * f (s⁻¹ • k))) := by
    simp_rw [← mul_assoc]
    exact (phase_times (inverseKernel g).integrable (hc k)
      (fun _ => by simp [offsetPhase,Complex.norm_exp])).mul_const _
  have h := T.waves.test (inverseKernel g).integrable (fun k => (hc k).mul continuous_const) hi
    (fun n x => (T.modulated a f s (shellShift s x)).2 n)
    (fun x => (T.modulated a f s (shellShift s x)).1)
  simpa only [← mul_assoc,integral_mul_const,shellShift_phase] using h

include T in
theorem quotient_cost (a : RegularBand A) (s : ℝ) :
    ‖shellRead dividedRing.test s A‖ ≤
      shellCost ringInverse.test * ‖shellRead centerRing.test s A‖ := by
  have h := same_radius T a centerRing.test ringInverse.test s
  simp only [ring_quotient] at h
  rw [tendsto_nhds_unique (T.read dividedRing.test s) h]
  apply shellRead_norm
  exact fun x => ((T.shift x).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (T.norm x))

#print axioms XuGap.NativeSchwartz.same_radius
#print axioms XuGap.NativeSchwartz.quotient_cost
end XuGap.NativeSchwartz
