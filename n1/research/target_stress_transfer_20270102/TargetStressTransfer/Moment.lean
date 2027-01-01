import TargetStressTransfer.Dilation

/-! Unit-integral rescaling preserves the L¹ cost and multiplies the absolute first moment by the radius. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
def mass (f : GoT.Test) := ∫ x, f x

def moment (f : GoT.Test) := ∫ x, ‖x‖ * ‖f x‖

theorem moment_nonneg (f : GoT.Test) : 0 ≤ moment f :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem moment_integrable (f : GoT.Test) : Integrable (fun x => ‖x‖ * ‖f x‖) := by
  simpa using f.integrable_pow_mul volume 1

def unitAt (f : GoT.Test) {R : ℝ} (p : 0 < R) : GoT.Test := (R^4)⁻¹ • spread f p

theorem unitAt_apply (f : GoT.Test) {R : ℝ} (p : 0 < R) (x : E4) :
    unitAt f p x = (R^4)⁻¹ • f (R⁻¹ • x) := rfl

theorem unit_mass (f : GoT.Test) {R : ℝ} (p : 0 < R) : mass (unitAt f p) = mass f := by
  unfold mass
  simp_rw [unitAt_apply]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume f p.le,
    finrank_euclideanSpace_fin,inv_smul_smul₀ (by positivity)]

theorem unit_cost (f : GoT.Test) {R : ℝ} (p : 0 < R) : cost (unitAt f p) = cost f := by
  unfold cost
  simp_rw [unitAt_apply,norm_smul,Real.norm_of_nonneg (show 0 ≤ (R^4)⁻¹ by positivity)]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖f x‖) p.le,
    finrank_euclideanSpace_fin, smul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem unit_moment (f : GoT.Test) {R : ℝ} (p : 0 < R) :
    moment (unitAt f p) = R * moment f := by
  have t : (fun x => ‖x‖ * ‖unitAt f p x‖) =
      (fun x => (R / R^4) * (‖R⁻¹ • x‖ * ‖f (R⁻¹ • x)‖)) := by
    funext x
    rw [unitAt_apply,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R^4)⁻¹),
      Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)]
    field_simp
  unfold moment
  rw [t,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖x‖ * ‖f x‖) p.le,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp

end
end TargetStressTransfer

#print axioms TargetStressTransfer.mass
#print axioms TargetStressTransfer.moment
#print axioms TargetStressTransfer.moment_nonneg
#print axioms TargetStressTransfer.moment_integrable
#print axioms TargetStressTransfer.unitAt
#print axioms TargetStressTransfer.unitAt_apply
#print axioms TargetStressTransfer.unit_mass
#print axioms TargetStressTransfer.unit_cost
#print axioms TargetStressTransfer.unit_moment
