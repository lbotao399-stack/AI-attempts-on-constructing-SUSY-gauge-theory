import XuGap.PhysicalContacts

/-!
# All constant-source tests and the normalized equation-field contact

The remaining rows can themselves meet at the insertion site.
The sum includes one term for each occupied ordered row.
-/

noncomputable section
open Matrix MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} (r : ActualU1FiniteRegulator)

theorem actualU1_contact_integral (B : Matrix (Fin k) r.slots ℂ) (u f : r.slots → ℂ) :
    (∫ U, originalProduct r U (appendedRows B u (r.physicalEquationRow U f))
      ∂linkMeasure r.geometry.n) =
    (∫ U, originalProduct r U B ∂linkMeasure r.geometry.n) * (u ⬝ᵥ equationVector r.spacing f) -
    ∑ j, (B *ᵥ equationVector r.spacing f) j *
      ∫ U, originalProduct r U (B.updateRow j u) ∂linkMeasure r.geometry.n := by
  let d := equationVector r.spacing f
  have hj (j : Fin k) (_ : j ∈ Finset.univ) :
      Integrable (fun U => (B *ᵥ d) j * originalProduct r U (B.updateRow j u))
        (linkMeasure r.geometry.n) :=
    (originalProduct_integrable r _).const_mul _
  simp_rw [originalProduct_contact]
  rw [integral_sub ((originalProduct_integrable r B).mul_const (u ⬝ᵥ d))
      (integrable_finset_sum _ hj),integral_finset_sum _ hj,integral_mul_const]
  simp_rw [integral_const_mul]
  rfl

theorem actualU1_equation_identity (B : Matrix (Fin k) r.slots ℂ) (u f : r.slots → ℂ) :
    r.originalExpectation (k+2) (fun U => appendedRows B u (r.physicalEquationRow U f)) =
      r.originalExpectation k (fun _ => B) * (u ⬝ᵥ equationVector r.spacing f) -
        ∑ j, (B *ᵥ equationVector r.spacing f) j *
          r.originalExpectation k (fun _ => B.updateRow j u) := by
  change (∫ U, originalProduct r U (appendedRows B u (r.physicalEquationRow U f))
    ∂linkMeasure r.geometry.n) / r.originalDenominator = _
  rw [actualU1_contact_integral,sub_div,Finset.sum_div,mul_div_right_comm]
  simp only [mul_div_assoc,FixedRegulator.originalExpectation,FixedRegulator.originalNumerator,
    numerator,originalProduct]

theorem actualU1_equation_gluino (g f : r.slots → ℂ) :
    r.originalExpectation 2
      (fun U => ![r.physicalFieldRow g,r.physicalEquationRow U f]) =
    (r.spacing^4 : ℝ) * (g ⬝ᵥ (charge *ᵥ f)) := by
  let B : Matrix (Fin 0) r.slots ℂ := fun j => Fin.elim0 j
  have he : (fun U => ![r.physicalFieldRow g,r.physicalEquationRow U f]) =
      fun U => appendedRows B (r.physicalFieldRow g) (r.physicalEquationRow U f) := by
    funext U i
    fin_cases i <;> rfl
  have hz : r.originalExpectation 0 (fun _ => B) = 1 :=
    actualU1_empty_unit r
  rw [he,actualU1_equation_identity,hz,Fintype.sum_empty,sub_zero,one_mul]
  exact equation_contact_units r.spacing_pos.le _ _

end XuGap

#print axioms XuGap.actualU1_contact_integral
#print axioms XuGap.actualU1_equation_identity
#print axioms XuGap.actualU1_equation_gluino
