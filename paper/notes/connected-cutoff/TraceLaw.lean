import TraceSwap
import MinorRatio

/-! # Absorbing the interior part of the heat prefactor into the two halves -/
namespace Paper.Reflection
open MeasureTheory Matrix YM.CF YM.CF.Lat Occupied
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+} (c : Lattice N) (u : ℝ) (k : ℕ)

def stripWeight (U : GaugeField (N*2)) : ℝ :=
  Real.exp (traceSum c u k U (traceStrip N 3 (2+k*2)))

def halfWeight (U : GaugeField (N*2)) : ℝ :=
  Real.exp (-traceSum c u k U (traceInterior N 3 (2+k*2) 0 (N.val/2)))

theorem traceSum_continuous (S : Finset (Lattice N)) :
    Continuous (fun U => traceSum c u k U S) := by
  let A := fun U : GaugeField (N*2) => hermitianWilson c (fermionLinks U)
  have ha : Continuous A := (hermitian_continuous c).comp links_continuous
  have hb : Continuous fun U => rsApprox (A U) k :=
    continuous_finsetSum _ fun i _ => (continuous_rsTerm i).comp ha
  have hp : Continuous fun U => approxP (A U) k :=
    (continuous_const (y := (1/2:ℝ))).smul ((continuous_const (y := (1:FieldOp N))).add
      (((continuous_const (y := (1/16:ℝ))).smul ha).mul hb))
  have hl : Continuous fun U => localTraceMatrix (A U) k :=
    ha.mul (((continuous_const (y := (2:ℝ))).smul hp).sub (continuous_const (y := (1:FieldOp N))))
  unfold traceSum traceSite
  refine continuous_finsetSum _ fun x _ => Continuous.sub (continuous_const.mul ?_) continuous_const
  refine continuous_finsetSum _ fun a _ => Complex.continuous_re.comp ?_
  exact (continuous_apply (x,a)).comp ((continuous_apply (x,a)).comp hl)

theorem stripWeight_continuous : Continuous (stripWeight c u k) :=
  (traceSum_continuous c u k _).rexp

theorem halfWeight_continuous : Continuous (halfWeight c u k) :=
  (traceSum_continuous c u k _).neg.rexp

variable (μ : Measure (GaugeField (N*2)))
def stripLaw := μ.withDensity fun U => ENNReal.ofReal (stripWeight c u k U)

instance stripLaw_finite [IsFiniteMeasure μ] : IsFiniteMeasure (stripLaw c u k μ) :=
  isFiniteMeasure_withDensity_ofReal
    ((stripWeight_continuous c u k).integrable_of_hasCompactSupport
      (μ:=μ) (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

theorem stripLaw_regular (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) :
    ∀ᵐ U ∂stripLaw c u k μ, Regular (fermionLinks U) :=
  h.filter_mono (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous μ _))

theorem stripLaw_ae (p : GaugeField (N*2) → Prop) :
    (∀ᵐ U ∂stripLaw c u k μ, p U) ↔ ∀ᵐ U ∂μ, p U := by
  rw [stripLaw,ae_withDensity_iff (stripWeight_continuous c u k).measurable.ennreal_ofReal]
  constructor
  · intro h
    exact h.mono fun _ hx => hx (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact fun h => h.mono fun _ hx _ => hx

theorem stripLaw_vacuum_pos [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) {m : ℝ} (hp : 0 < massPartition c μ m) :
    0 < massPartition c (stripLaw c u k μ) m := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) (Ne.symm ?_)
  intro he
  have ht := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable c (stripLaw_regular c u k μ h) m).norm).mp he
  exact hp.ne' ((integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable c h m).norm).mpr ((stripLaw_ae c u k μ _).mp ht))

theorem stripLaw_integral (f : GaugeField (N*2) → ℂ) :
    (∫ U, f U ∂stripLaw c u k μ) = ∫ U, (stripWeight c u k U : ℂ) * f U ∂μ := by
  rw [stripLaw,integral_withDensity_eq_integral_toReal_smul
    (stripWeight_continuous c u k).measurable.ennreal_ofReal
    (ae_of_all μ (fun _ => ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  exact ae_of_all μ fun U => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ stripWeight c u k U from (Real.exp_pos _).le),
      Complex.real_smul]

def fullWeight (U : GaugeField (N*2)) : ℝ :=
  Real.exp ((Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2)))
    (hermitianWilson c (fermionLinks U)))).re / 2)

theorem heat_strip_formula (hN : Even N.val)
    (O : GaugeField (N*2) → Grassmann N) :
    let t := 8 * Real.log (N.val:ℝ)^2
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    heatMoment c (stripLaw c t j μ) O =
      ∫ U, ((halfWeight c t j U * halfWeight c t j (mirrorFineLinks U) *
        fullWeight c t U : ℝ) : ℂ) * perturbed c U (minorHeatError c U t) (O U) ∂μ := by
  intro t j
  rw [heatMoment,stripLaw_integral]
  apply integral_congr_ae
  refine ae_of_all μ fun U => ?_
  dsimp only
  rw [heatReading,← mul_assoc,← Complex.ofReal_mul,allOrdersRatio,traceRatio]
  exact congrArg (fun a : ℝ => (a:ℂ) * perturbed c U (minorHeatError c U t) (O U))
    (traceStrip_reflected_factor c t j U hN _)

end
end Paper.Reflection
