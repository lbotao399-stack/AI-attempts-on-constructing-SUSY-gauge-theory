import TargetCenteredSusceptibility.Minor

/-! A bound using four readings with a single denominator and the norm of just one recovering row. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
open TargetReconstruction
variable {N : ℕ+} {c : SU2 → ℝ}
variable {Z : Matrix Paper.Field Paper.Field ℂ}

theorem bound_sum (r : Bool → ℂ) (W : Bool → Bool → ℂ) {T : ℝ}
    (h : ∀ u v, ‖W u v‖ ≤ T) :
    ‖(1/8 : ℂ) * ∑ u, ∑ v, (r u * r v) * W u v‖ ≤
      1/8 * (∑ u, ‖r u‖)^2 * T := by
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have e : (∑ u, ‖r u‖)^2 * T = ∑ u, ∑ v, ‖r u‖ * ‖r v‖ * T := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [mul_assoc,e]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  apply Finset.sum_le_sum
  intro u _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro v _
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h u v) (by positivity)

theorem price (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z) (s : OnSupport N c)
    (r : Bool → ℂ) (hr : ∀ v, ∑ u, r u * Z (.bilinear u) (.bilinear v) = 1)
    {T : ℝ} (hT : ∀ u v, ‖zeroMode N a β c Z u v‖ ≤ T) :
    |a|^8 * ‖(nativePoly N β c true).coeff 2 -
      3 * (Fintype.card (Lattice N) : ℂ)‖ ≤
      1/8 * (∑ u, ‖r u‖)^2 * T := by
  have t := bound_sum r _ hT
  rw [← matching _ _ _ hc h r hr,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at t
  rw [contact hc s,add_sub_cancel_right]
  exact t

theorem restore (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (ha : 0 < a)
    (h : Blocks Z) (s : OnSupport N c) (r : Bool → ℂ)
    (hr : ∀ v, ∑ u, r u * Z (.bilinear u) (.bilinear v) = 1)
    {T : ℝ} (hT : ∀ u v, ‖zeroMode N a β c Z u v‖ ≤ T) :
    ‖(nativePoly N β c true).coeff 2‖ ≤
      3 * (Fintype.card (Lattice N) : ℝ) + ((∑ u, ‖r u‖)^2 * T) / (8*a^8) := by
  have t := price a β hc h s r hr hT
  rw [abs_of_pos ha,contact hc s,add_sub_cancel_right] at t
  rw [contact hc s,add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp
  · rw [le_div_iff₀ (by positivity : 0 < 8*a^8)]
    linarith

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.bound_sum
#print axioms TargetCenteredSusceptibility.price
#print axioms TargetCenteredSusceptibility.restore
