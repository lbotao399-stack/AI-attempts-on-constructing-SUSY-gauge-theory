import SelectedSector.GaugeMonomial

/-! Normalized coefficients on any common lift with the specified
link marginal. In particular the link Haar base itself works.
No inverse Majorana matrix enters the zero-mass statement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Ω → s.reference.gaugeConfig}

def Monomial.valueAt (s : ActualU1ResidualStage) (a : Monomial s.reference)
    (U : s.reference.gaugeConfig) : ℂ := integrand s a U / s.Z

theorem Monomial.evaluate (s : ActualU1ResidualStage) (a : Monomial s.reference)
    (U : s.reference.gaugeConfig) :
    valueAt s a U = a.factor U * density s.reference id s.mass _ a.rows U := by
  rw [valueAt,integrand,density,mul_div_assoc]
  rfl

theorem Monomial.lift (a : Monomial s.reference) (hl : Measurable l)
    (hp : Measure.map l μ = linkMeasure s.reference.geometry.n) :
    Integrable (valueAt s a ∘ l) μ ∧ (∫ ω, valueAt s a (l ω) ∂μ) = read s a := by
  have hi : Integrable (valueAt s a) (Measure.map l μ) := by
    rw [hp]
    exact (integrable (s:=s) a).div_const _
  refine ⟨hi.comp_measurable hl,?_⟩
  rw [← integral_map hl.aemeasurable hi.aestronglyMeasurable,hp]
  exact integral_div _ _

theorem Monomial.zero (a : Monomial r) (e : a.factor = 1) :
    read (ActualU1ResidualStage.zeroRef r) a = r.originalExpectation a.fields.length a.rows := by
  rw [one _ e,residual_zero_read]

theorem Monomial.sea_read (a : Monomial s.reference) (hl : Measurable l)
    (hp : Measure.map l μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho) :
    (∫ ω, a.factor (l ω) *
      (fieldWord (l ω) s.mass a.fields.length (a.rows (l ω)) / vacuum (l ω) s.mass)
        ∂sea s.reference μ l s.mass) = read s a := by
  rw [sea_integral _ _ _ _ hl (residual_mass_pos s hr),← (lift a hl hp).2]
  apply integral_congr_ae
  filter_upwards with ω
  rw [evaluate,density_ratio _ _ _ (residual_mass_pos s hr),Complex.real_smul]
  rw [mul_left_comm]
  rfl

#print axioms XuGap.SelectedSector.Monomial.valueAt
#print axioms XuGap.SelectedSector.Monomial.evaluate
#print axioms XuGap.SelectedSector.Monomial.lift
#print axioms XuGap.SelectedSector.Monomial.zero
#print axioms XuGap.SelectedSector.Monomial.sea_read
end XuGap.SelectedSector
