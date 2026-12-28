import XuGap.IntegratedContacts
import XuGap.TupleLaw

/-!
# The exact normalized contact with gauge-dependent tests

Both tests can depend on the links. On a compact torus continuous
representatives give genuine integrable expressions. The bare identity
also holds with the totalized Bochner convention.
-/

noncomputable section
open Matrix MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

variable (r : ActualU1FiniteRegulator)

theorem actualU1Law_integral (f : r.gaugeConfig → ℂ) :
    (∫ U, f U ∂actualU1Law r) =
      (∫ U, ((ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) *
        vacuum U masslessTuning) * f U ∂linkMeasure r.geometry.n) /
        actualU1VacuumDenominator r := by
  rw [← (actualU1Law_tuple r).integral_comp (tupleConfig_embedding r.geometry.n),
    vacuumLaw_integral r.geometry.even,← tupleConfig_integral,actualU1_partition,← integral_div]
  simp only [normalizedVacuum,Complex.real_smul,Complex.ofReal_div,vacuumDensity_as_complex,
    tupleConfig_weight,masslessTuning,div_mul_eq_mul_div]

theorem actualU1_equation_dynamic (g f : r.gaugeConfig → r.slots → ℂ) :
    r.originalExpectation 2
      (fun U => ![r.physicalFieldRow (g U),r.physicalEquationRow U (f U)]) =
      ∫ U, (r.spacing^4 : ℝ) * (g U ⬝ᵥ (charge *ᵥ f U)) ∂actualU1Law r := by
  let B : Matrix (Fin 0) r.slots ℂ := fun j => Fin.elim0 j
  rw [actualU1Law_integral,FixedRegulator.originalExpectation,FixedRegulator.originalNumerator,
    numerator]
  refine congrArg (fun z => z / r.originalDenominator) ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  have h := originalProduct_contact r U B (r.physicalFieldRow (g U)) (f U)
  rw [Fintype.sum_empty,sub_zero,FixedRegulator.physicalFieldRow,
    equation_contact_units r.spacing_pos.le] at h
  have he : ![r.physicalFieldRow (g U),r.physicalEquationRow U (f U)] =
      appendedRows B (r.physicalFieldRow (g U)) (r.physicalEquationRow U (f U)) := by
    funext i
    fin_cases i <;> rfl
  dsimp only
  rw [he,← fieldWord_empty]
  exact h

end XuGap

#print axioms XuGap.actualU1Law_integral
#print axioms XuGap.actualU1_equation_dynamic
