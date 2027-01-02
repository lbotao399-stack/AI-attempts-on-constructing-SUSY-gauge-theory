import MinorShift
import MinorSchedule
import MarkedLimit

/-! # The tilted heat insertion on the regular set

The gauge law need only be finite and supported almost everywhere on regular
links. Compactness at each fixed volume suffices for all heat times.
-/
namespace Paper.Occupied
open MeasureTheory YM.CF YM.CF.Lat
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- The matrix entering the heat Gaussian is continuous on the support. -/
theorem heat_pair_continuous (cut : Lattice N) (u : ℝ) :
    ContinuousOn (fun U => pairForm cut U + minorHeatError cut U u)
      {U | Regular (fermionLinks U)} := by
  let A := fun U : GaugeField (N*2) => hermitianWilson cut (fermionLinks U)
  let f := fun x : ℝ => Real.tanh (u*x/2)
  let s := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  have ha : Continuous A := (hermitian_continuous cut).comp links_continuous
  have hf : Continuous f := by
    have hu : Continuous fun x : ℝ => u*x/2 := (continuous_const.mul continuous_id').div_const 2
    simp only [f, Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp hu).div (Real.continuous_cosh.comp hu)
      (fun _ => (Real.cosh_pos _).ne')
  have hs (U) (h : U ∈ s) : Safe (A U) := by
    have q := band adjointHom (fermionLinks U) cut (plaq_regular _ h)
    rw [hermitian_is] at q
    exact q
  have hc : ContinuousOn (fun U => cfc f (A U)) s := by
    refine ContinuousOn.cfc' (isCompact_closedBall (0:ℝ) 16) f ha.continuousOn ?_ ?_ hf.continuousOn
    · intro U h x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (spectrum.norm_le_norm_of_mem hx).trans (hs U h).bound
    · exact fun U h => (hs U h).self
  have hb : ContinuousOn (fun U => onSpin chargeConj *
      ((1/2:ℝ) • (1 + onSpin gammaFive * cfc f (A U)))) s :=
    continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_const.mul hc)).const_smul (1/2:ℝ))
  refine hb.congr fun U _ => ?_
  rw [pairForm, minorHeatError, ← mul_add, add_sub_cancel]

variable (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
variable {O : GaugeField (N*2) → Grassmann N} (hO : Tame O)
include h hO

theorem heat_perturbed_integrable (u : ℝ) :
    Integrable (fun U => perturbed cut U (minorHeatError cut U u) (O U)) μ := by
  have g := tame_gaussian (masked_entry (heat_pair_continuous cut u))
  obtain ⟨a,C,b⟩ := (g.mul hO) berezinOn
  refine ((Integrable.of_bound a.aestronglyMeasurable C (ae_of_all μ b)).div_const
    (massIntegral N)).congr ?_
  filter_upwards [h] with U hu
  rw [masked_eq _ hu]
  rfl

theorem heat_integrable :
    Integrable (fun U => (Reflection.allOrdersRatio cut U : ℂ) *
      perturbed cut U (minorHeatError cut U (8 * Real.log (N.val:ℝ)^2)) (O U)) μ := by
  have hR : ContinuousOn (Reflection.allOrdersRatio cut) {U | Regular (fermionLinks U)} :=
    Reflection.trace_ratio_continuous cut _ _
  have hm : AEStronglyMeasurable (Reflection.allOrdersRatio cut) μ :=
    Reflection.trace_ratio_measurable cut _ _ h
  have hk : IsCompact {U : GaugeField (N*2) | Regular (fermionLinks U)} :=
    (regular_closed.preimage links_continuous).isCompact
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hR
  refine (heat_perturbed_integrable cut h hO _).bdd_mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) (c := C) ?_
  filter_upwards [h] with U hu
  rw [Complex.norm_real]
  exact hC U hu

end
end Paper.Occupied
