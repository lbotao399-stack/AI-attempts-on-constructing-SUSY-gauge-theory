import ResidualLaw.SeaVariation

/-! The full spectral block can be read on either end. Charge transport
uses the true massive inverse, even at unit mass. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
open scoped ComplexConjugate

include h in
theorem sea_mass_transfer (t : ℝ) :
    (massive U t)ᵀ * charge = charge * massive U t := by
  rw [massive,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
    Matrix.transpose_one,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,move_charge h,
    mul_add,mul_smul_comm,mul_smul_comm,mul_one]

include h hm hm1 in
theorem sea_K_transfer : (sea_K U m)ᵀ * charge = charge * sea_K U m := by
  have a : (sea_K U m)ᵀ * charge * massive U m = charge * sea_K U m * massive U m := by
    rw [mul_assoc,← sea_mass_transfer β U h,← mul_assoc,← Matrix.transpose_mul,
      sea_K_left β U h hm hm1,mul_assoc,sea_K_right β U h hm hm1,
      Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,move_charge h,mul_sub,mul_one]
  have b := congrArg (fun X => X * (massive U m)⁻¹) a
  simpa only [mul_assoc,(sea_inverse_pair β U h hm hm1).2,mul_one] using b

include h hm hm1 in
theorem sea_at_skew (s : ℝ) :
    (atom U s * sea_K U m * (-charge))ᵀ = -(atom U s * sea_K U m * (-charge)) := by
  apply charge_skew_form
  rw [Matrix.transpose_mul,mul_assoc,atom_charge h,← mul_assoc,sea_K_transfer β U h hm hm1,
    mul_assoc,sea_project_K β U h hm hm1]

include h hm hm1 in
theorem sea_at_flip (s : ℝ) (x y : Test (Slot n)) :
    sea_at U m s x y = -sea_at U m s y x :=
  skew_tests (sea_at_skew β U h hm hm1 s) _ _

include h hm hm1 in
theorem sea_at_two (s t : ℝ) (x y : Test (Slot n)) :
    ((x ᵥ* atom U s) ᵥ* sea_covariance U m) ⬝ᵥ (y ᵥ* atom U t) =
      if s = t then sea_at U m s x y else 0 := by
  rw [sea_covariance,Matrix.vecMul_vecMul,← mul_assoc]
  split
  · next e =>
      subst t
      apply project_second _ (sea_at_skew β U h hm hm1 s)
      rw [← mul_assoc,← mul_assoc,(atom_fibre h s).sq]
  · next e =>
      rw [skew_tests (sea_at_skew β U h hm hm1 s),Matrix.vecMul_vecMul,
        ← mul_assoc,← mul_assoc,(atom_fibre h t).disjoint (atom_fibre h s) (Ne.symm e),
        zero_mul,zero_mul,Matrix.vecMul_zero,zero_dotProduct,neg_zero]

theorem sea_at_sum {S : Finset ℝ} (p : Resolves U S) (x y : Test (Slot n)) :
    ∑ s ∈ S, sea_at U m s x y = (x ᵥ* sea_covariance U m) ⬝ᵥ y := by
  have e := row_sum_metric S (fun s => x ᵥ* (atom U s * sea_K U m * (-charge))) (conjugated y)
  simp only [rowMetric,conjugated_twice,← row_mul_sum,← Finset.sum_mul,p.2,one_mul] at e
  exact e.symm

#print axioms XuGap.sea_mass_transfer
#print axioms XuGap.sea_K_transfer
#print axioms XuGap.sea_at_skew
#print axioms XuGap.sea_at_flip
#print axioms XuGap.sea_at_two
#print axioms XuGap.sea_at_sum
end XuGap
