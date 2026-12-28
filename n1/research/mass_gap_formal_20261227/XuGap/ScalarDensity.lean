import XuGap.ScalarSection
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Moving each cyclic component to a common finite measure

The square root of the Radon–Nikodym derivative is zero where
the corresponding constituent is absent.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) (y : H) [CompleteSpace H]

theorem JointSpectrum.part_density (s : ScalarSection (J.vectorMeasure y)) (x : H) :
    J.vectorMeasure (J.cyclicPart y x) =
      spectralDensity (J.vectorMeasure y) (fun k => ‖J.scalarLift y s x k‖^2) := by
  ext A hA
  rw [J.setMeasure hA,← J.part_read y x (setSymbol_bounded hA),J.scalar_norm,
    scalar_square,spectralDensity,withDensity_apply _ hA,← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [s.version (J.scalarPart y (J.read (setSymbol A) x)),
    J.scalar_lift_mul y s x (setSymbol_bounded hA)] with k hv hk
  rw [← hv]
  change ENNReal.ofReal (‖J.scalarLift y s (J.read (setSymbol A) x) k‖^2) = _
  rw [hk]
  by_cases h : k ∈ A <;> simp [setSymbol,joint_split,h]

variable {ν μ : Measure Momentum} [IsFiniteMeasure ν] [IsFiniteMeasure μ]

def scalarWeight (ν μ : Measure Momentum) (k : Momentum) : ℂ :=
  (Real.sqrt ((ν.rnDeriv μ k).toReal) : ℝ)

theorem scalarWeight_measurable (ν μ : Measure Momentum) :
    Measurable (scalarWeight ν μ) :=
  Complex.continuous_ofReal.measurable.comp
    ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sqrt)

theorem scalarWeight_density (h : ν ≪ μ) {a : Momentum → ℂ} (ha : Measurable a) :
    spectralDensity ν (fun k => ‖a k‖^2) =
      spectralDensity μ (fun k => ‖scalarWeight ν μ k * a k‖^2) := by
  have t := Measure.withDensity_rnDeriv_eq ν μ h
  unfold spectralDensity
  conv_lhs => rw [← t]
  rw [← withDensity_mul μ (Measure.measurable_rnDeriv _ _)
    (ha.norm.pow_const 2).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with k hk
  rw [Pi.mul_apply,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [scalarWeight,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hk.ne]

theorem scalarWeight_ae (h : ν ≪ μ) {a b : Momentum → ℂ} (ha : a =ᵐ[ν] b) :
    ∀ᵐ k ∂μ, scalarWeight ν μ k * a k = scalarWeight ν μ k * b k := by
  have hp : ∀ᵐ k ∂μ, ν.rnDeriv μ k ≠ 0 → a k = b k := by
    rw [← ae_withDensity_iff (Measure.measurable_rnDeriv _ _),Measure.withDensity_rnDeriv_eq _ _ h]
    exact ha
  filter_upwards [hp] with k hk
  by_cases h0 : ν.rnDeriv μ k = 0
  · simp [scalarWeight,h0]
  rw [hk h0]

#print axioms XuGap.JointSpectrum.part_density
#print axioms XuGap.scalarWeight_measurable
#print axioms XuGap.scalarWeight_density
#print axioms XuGap.scalarWeight_ae

end XuGap
