import TargetStressTransfer.Parts

/-! Real dilation of an arbitrary Schwartz test on the original four coordinates, with the exact derivative and Lebesgue factors. -/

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
def dilate {R : ℝ} (p : 0 < R) : E4 ≃L[ℝ] E4 where
  toFun x := R⁻¹ • x
  invFun x := R • x
  map_add' x y := smul_add _ _ _
  map_smul' r x := smul_comm _ _ _
  left_inv x := smul_inv_smul₀ p.ne' x
  right_inv x := inv_smul_smul₀ p.ne' x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def spread (f : GoT.Test) {R : ℝ} (p : 0 < R) : GoT.Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilate p) f

theorem scaled_diff (f : GoT.Test) {R : ℝ} (p : 0 < R) (μ : Fin 4) (n : ℕ) (x : E4) :
    (diff μ)^[n] (spread f p) x = (R⁻¹)^n • ((diff μ)^[n] f) (R⁻¹ • x) := by
  induction n generalizing x with
  | zero => rw [pow_zero,one_smul];rfl
  | succ n ih =>
    let g := (diff μ)^[n] f
    have t := ((g.hasFDerivAt (dilate p x)).comp x (dilate p).hasFDerivAt).const_smul ((R⁻¹)^n)
    have h : ⇑((diff μ)^[n] (spread f p)) = (R⁻¹)^n • ((⇑g) ∘ dilate p) := funext ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ f]
    change fderiv ℝ ((diff μ)^[n] (spread f p)) x (axis μ) =
      (R⁻¹)^(n+1) • fderiv ℝ g (R⁻¹ • x) (axis μ)
    rw [h,t.fderiv,pow_succ]
    change (R⁻¹)^n • fderiv ℝ g (R⁻¹ • x) (R⁻¹ • axis μ) = _
    rw [map_smul,smul_smul]

theorem scaled_cost (f : GoT.Test) {R : ℝ} (p : 0 < R) (μ : Fin 4) (n : ℕ) :
    cost ((diff μ)^[n] (spread f p)) = cost ((diff μ)^[n] f) * R^4 / R^n := by
  unfold cost
  simp_rw [scaled_diff,norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr p.le) n)]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖((diff μ)^[n] f) x‖) p.le,finrank_euclideanSpace_fin,inv_pow,smul_eq_mul]
  ring

theorem cost_spread (f : GoT.Test) {R : ℝ} (p : 0 < R) :
    cost (spread f p) = cost f * R^4 := by
  simpa using scaled_cost f p 0 0

end
end TargetStressTransfer

#print axioms TargetStressTransfer.dilate
#print axioms TargetStressTransfer.spread
#print axioms TargetStressTransfer.scaled_diff
#print axioms TargetStressTransfer.scaled_cost
#print axioms TargetStressTransfer.cost_spread
