import XuGap.PhysicalContact

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The inverse charge, source ordering and the physical cell volume
-/

open XuGap.ActualU1WilsonFrameU01

theorem charge_sq : chargeSpin * chargeSpin = -1 := by
  rw [charge_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem charge_inverse {n : ℕ} : -charge * charge (n := n) = 1 := by
  rw [neg_mul,charge,liftSpin_mul,charge_sq,liftSpin_neg,liftSpin_one,neg_neg]

variable (r : XuGap.ActualU1FiniteRegulator)

def eqDual (g : r.slots → ℂ) : r.slots → ℂ :=
  ((r.spacing * Real.sqrt r.spacing:ℝ):ℂ) • (g ᵥ* (-charge))

theorem dual_equation (g : r.slots → ℂ) (U : r.gaugeConfig) :
    eqDual r g ᵥ* majoranaMatrix U masslessTuning = r.physicalEquationRow U g := by
  rw [eqDual,Matrix.vecMul_smul,Matrix.vecMul_vecMul,majoranaMatrix,
    ← mul_assoc,charge_inverse,one_mul]
  rfl

theorem smeared_vector (f : r.slots → ℂ) :
    r.physicalFieldRow f = ((r.spacing^2 * Real.sqrt r.spacing:ℝ):ℂ) • f := rfl

theorem contact_volume (f g : r.slots → ℂ) :
    eqDual r g ⬝ᵥ r.physicalFieldRow f =
      (r.spacing:ℂ)^4 * ((g ᵥ* (-charge)) ⬝ᵥ f) := by
  rw [eqDual,smeared_vector,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_mul]
  have h : r.spacing * Real.sqrt r.spacing * (r.spacing^2 * Real.sqrt r.spacing) =
      r.spacing^4 := by
    calc
      _ = r.spacing^3 * (Real.sqrt r.spacing)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt r.spacing_pos.le]; ring
  rw [h,Complex.ofReal_pow]

theorem equation_contact {k : ℕ} (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0)
    (f : Fin k → r.slots → ℂ) (u g : r.slots → ℂ) :
    fieldWord U masslessTuning (k+2) (extendTest f u (r.physicalEquationRow U g)) =
      (eqDual r g ⬝ᵥ u) * fieldWord U masslessTuning k f -
      ∑ j, (eqDual r g ⬝ᵥ f j) * fieldWord U masslessTuning k (Function.update f j u) := by
  rw [← dual_equation]
  exact field_contact _ _ _ ha _ _ _

#print axioms XuGap.OriginalMeasure.charge_sq
#print axioms XuGap.OriginalMeasure.charge_inverse
#print axioms XuGap.OriginalMeasure.dual_equation
#print axioms XuGap.OriginalMeasure.smeared_vector
#print axioms XuGap.OriginalMeasure.contact_volume
#print axioms XuGap.OriginalMeasure.equation_contact

end XuGap.OriginalMeasure
