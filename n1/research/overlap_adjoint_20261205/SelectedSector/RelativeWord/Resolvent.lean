import RelativeWord.Orientation

/-! For a normal matrix the norm of its square is the square of its norm. Apply the C-star identity twice. -/
namespace XuGap.RelativeWord
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU2VacuumSign ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
local notation "Z" => ((1-m:ℝ):ℂ) • (1-D)
local notation "T" => binMatrix Z

omit [NeZero n] in
theorem square (A : Op n) (h : Commute (star A) A) :
    ‖A*A‖ = ‖A‖^2 := by
  have e : ‖A*A‖^2 = (‖A‖^2)^2 := by
    calc
      _ = ‖star (A*A) * (A*A)‖ := by rw [CStarRing.norm_star_mul_self,pow_two]
      _ = ‖star (star A * A) * (star A * A)‖ := by
        rw [star_mul,h.mul_mul_mul_comm,star_mul,star_star]
      _ = _ := by simp only [CStarRing.norm_star_mul_self,pow_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp e

theorem split : M = 1-Z := by
  unfold massive
  module

include g hm u in
theorem small : ‖Z‖ < 1 := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr u)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (sub_nonneg.mpr u)
    (overlap_complement_norm β U g)) (sub_lt_self _ hm)

include g hm u in
theorem lift (A : Op n) (d : Commute A D) : Commute A T :=
  binMatrix_commute_of Z A (small β U g m hm u)
    (((Commute.one_right A).sub_right d).smul_right _)

end

/-! The binomial transformation is normal, commutes with the physical kinetic matrix and has norm at most the reciprocal square root of the positive mass. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU2VacuumSign ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
local notation "Z" => ((1-m:ℝ):ℂ) • (1-D)
local notation "T" => binMatrix Z

include g hm u

theorem normal : Commute (star T) T := by
  have e : Commute (star D) D := actual_overlap_normal β U g
  exact lift β U g m hm u _ (lift β U g m hm u _ e).symm.star_left

theorem kinetic : Commute (star (D*T)) (D*T) := by
  have e : Commute (star D) D := actual_overlap_normal β U g
  have a := lift β U g m hm u _ e
  rw [star_mul]
  exact (a.symm.star_left.mul_right (normal β U g m hm u)).mul_left (e.mul_right a)

theorem inverse : (T*T)*M = 1 := by
  rw [split]
  exact binMatrix_square_mul Z (small β U g m hm u)

theorem cost : ‖T‖ ≤ (Real.sqrt m)⁻¹ := by
  rw [← Real.sqrt_inv,Real.le_sqrt (norm_nonneg _) (by positivity),
    ← square T (normal β U g m hm u),← one_div,le_div_iff₀ hm]
  have a := inverse β U g m hm u
  rw [split,mul_sub,mul_one,sub_eq_iff_eq_add] at a
  have z : ‖Z‖ ≤ 1-m := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr u)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr u) (overlap_complement_norm β U g)
  have i : ‖T*T‖ ≤ 1 + ‖T*T‖ * (1-m) := by
    calc
      _ = ‖1 + (T*T)*Z‖ := congrArg norm a
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_one.le)
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left z (norm_nonneg _))))
  nlinarith

end

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.square
#print axioms XuGap.RelativeWord.split
#print axioms XuGap.RelativeWord.small
#print axioms XuGap.RelativeWord.lift
#print axioms XuGap.RelativeWord.normal
#print axioms XuGap.RelativeWord.kinetic
#print axioms XuGap.RelativeWord.inverse
#print axioms XuGap.RelativeWord.cost
