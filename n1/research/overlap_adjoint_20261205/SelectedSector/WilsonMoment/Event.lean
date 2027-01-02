import WilsonMoment.Uniform

/-! An exponential bound on the unaltered density controls every measurable event forcing the specified total regional square. No division by the event probability. -/
namespace XuGap.WilsonMoment
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open PatchGap (Plaquette)
open PhysicalComparison (energy)
variable {m : ℕ} [NeZero m] (S : Finset (Plaquette m))
    {p : Config m → ℝ} (hp : Integrable p (linkMeasure m)) (hn : ∀ V, 0 ≤ p V)
    (E : Set (Config m)) (hE : MeasurableSet E) {A r x : ℝ}
    (h : ∀ V ∈ E, x ≤ energy V S)

include hp hn hE h in
theorem tail_bound (hr : 0 ≤ r)
    (hi : Integrable (fun V => p V * test r S V) (linkMeasure m))
    (hm : (∫ V, p V * test r S V ∂linkMeasure m) ≤ A) :
    (∫ V in E, p V ∂linkMeasure m) ≤ A * Real.exp (-(r*x)) := by
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [← integral_mul_const]
  refine (setIntegral_mono_on (hp.integrableOn.mul_const _) hi.integrableOn hE ?_).trans
    ((setIntegral_le_integral hi (Eventually.of_forall (fun V =>
      mul_nonneg (hn V) (Real.exp_pos _).le))).trans hm)
  intro V hV
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h V hV) hr)) (hn V)

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.tail_bound
