import TargetVacuumContinuation.Exponential

/-! Differentiation with respect to the complex bare coupling. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S w : Ω → ℝ} {C : ℝ}

theorem coupled (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hw : Integrable w μ) (z : ℂ) :
    HasDerivAt (tilt μ S w) (tilt μ S (fun U => S U * w U) z) z := by
  have hn : {t : ℂ | |t.re| < |z.re| + 1} ∈ 𝓝 z :=
    Complex.continuous_re.abs.continuousAt.preimage_mem_nhds (gt_mem_nhds (lt_add_one _))
  have h := marked hs hc hw
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t U => Complex.exp (t * S U) * w U)
    (F' := fun t U => Complex.exp (t * S U) * ↑(S U * w U))
    hn (Eventually.of_forall fun t => (density hs hc hw t).aestronglyMeasurable)
    (density hs hc hw z) (density hs hc h z).aestronglyMeasurable
    ?_ (h.norm.const_mul (Real.exp ((|z.re| + 1) * C))) ?_).2
  · refine Eventually.of_forall fun U t ht => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (exp_le hc U (le_of_lt ht)) (norm_nonneg _)
  · refine Eventually.of_forall fun U t _ => ?_
    simpa only [Complex.ofReal_mul, one_mul, mul_assoc] using
      (((hasDerivAt_id' t).mul_const (S U : ℂ)).cexp.mul_const (w U : ℂ))

theorem entire (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hw : Integrable w μ) :
    Differentiable ℂ (tilt μ S w) := fun z => (coupled hs hc hw z).differentiableAt

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.coupled
#print axioms TargetVacuumContinuation.entire
