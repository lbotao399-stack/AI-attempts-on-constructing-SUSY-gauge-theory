import OrderedLinks.Actual

/-! Both expansions in (10.24) use the same signed residual, with the window on the left and the terminal precision on the right. No commutation is needed. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

theorem neumann (s : ‖A*C-1‖ < 1) :
    HasSum (fun n : ℕ => (-(A*C-1))^(n+1)) ((A*C)⁻¹-1) := by
  let X := -(A*C-1)
  have hX : ‖X‖ < 1 := by rwa [show X = -(A*C-1) from rfl,norm_neg]
  have e : 1-X = A*C := by rw [show X = -(A*C-1) from rfl,neg_sub,sub_sub_cancel]
  have p := mul_neg_geom_series X hX
  rw [e] at p
  have q := (summable_geometric_of_norm_lt_one hX).hasSum
  rw [← Matrix.inv_eq_right_inv p] at q
  refine (hasSum_nat_add_iff 1).mpr ?_
  simpa only [Finset.sum_range_one,pow_zero,sub_add_cancel] using! q

theorem inverse_correction (s : ‖A*C-1‖ < 1) :
    HasSum (fun n : ℕ => (-(A*C-1))^(n+1)*A) (C⁻¹-A) := by
  have q := (neumann s).mul_right A
  rw [sub_mul,one_mul,Matrix.mul_inv_rev] at q
  have u : IsUnit (A*C) := by
    have h : ‖1-A*C‖ < 1 := by rwa [norm_sub_rev]
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  have b := isUnit_of_mul_isUnit_left u
  rwa [mul_assoc,Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det A |>.mp b),mul_one] at q

theorem shifted_correction (s : ‖A*C-1‖ < 1) :
    HasSum (fun n : ℕ => C * (-(A*C-1))^(n+1)) (A⁻¹-C) := by
  have q := (neumann s).mul_left C
  rw [mul_sub,mul_one,Matrix.mul_inv_rev] at q
  have u : IsUnit (A*C) := by
    have h : ‖1-A*C‖ < 1 := by rwa [norm_sub_rev]
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  have b := isUnit_of_mul_isUnit_right u
  rwa [← mul_assoc,Matrix.mul_nonsing_inv C (Matrix.isUnit_iff_isUnit_det C |>.mp b),one_mul] at q

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.neumann
#print axioms XuGap.WindowLog.inverse_correction
#print axioms XuGap.WindowLog.shifted_correction
