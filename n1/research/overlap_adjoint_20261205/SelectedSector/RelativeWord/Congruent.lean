import RelativeWord.Resolvent

/-! Opposite masses have identical squared singular values by the exact overlap circle identity. After normalizing by the positive mass the reflected operator is unitary. -/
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

theorem line : M = D + (m:ℂ) • (1-D) := by
  unfold massive
  module

include g in
theorem gram :
    star (massive U (-m)) * massive U (-m) = star M * M := by
  rw [line,line,Complex.ofReal_neg]
  simp only [star_add,star_smul,star_sub,star_one,star_neg,
    show star (m:ℂ)=(m:ℂ) from Complex.conj_ofReal _,mul_smul_comm,smul_mul_assoc,
    mul_add,add_mul,mul_sub,sub_mul,mul_one,one_mul]
  rw [actual_overlap_circle β U g]
  module

include g hm u in
theorem reflected : ‖massive U (-m) * (T*T)‖ = 1 := by
  have a := mul_eq_one_comm.mp (inverse β U g m hm u)
  refine BareBound.op_one ?_
  rw [star_mul,mul_assoc,← mul_assoc (star (massive U (-m))),gram β U g,
    mul_assoc (star M),a,mul_one,← star_mul,a,star_one]

include g hm u in
theorem contraction : ‖D * (T*T)‖ ≤ 1 := by
  have a := mul_eq_one_comm.mp (inverse β U g m hm u)
  have e : D * (T*T) = (1/2:ℂ) • (1 + massive U (-m) * (T*T)) := by
    conv => rhs; arg 2; lhs; rw [← a]
    rw [← add_mul,← smul_mul_assoc]
    congr 1
    rw [line,line,Complex.ofReal_neg]
    module
  rw [e,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have h := norm_add_le (1:Op n) (massive U (-m) * (T*T))
  rw [norm_one,reflected β U g m hm u] at h
  linarith

end

/-! Conjugate the massive bilinear form to the reference charge. The transformed massless form and the transformed equation row operator are both contractions. -/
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

omit hm u in
theorem charge_form : Zᵀ*charge = charge*Z := by
  have e := actual_massive_charge_bilinear β U g m
  rw [split,Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,one_mul,mul_one] at e
  exact sub_right_inj.mp e

theorem massive_form : Tᵀ * majoranaMatrix U m * T = charge := by
  rw [majoranaMatrix,split]
  exact binMatrix_congr_to_C charge Z (small β U g m hm u) (charge_form β U g m)

theorem massless_form : ‖Tᵀ * majoranaMatrix U masslessTuning * T‖ ≤ 1 := by
  rw [majoranaMatrix,massive_zero,← mul_assoc,binMatrix_bilinear charge Z
      (small β U g m hm u) (charge_form β U g m),
    mul_assoc charge,(lift β U g m hm u _ (Commute.refl D)).symm.eq,
    mul_assoc,mul_assoc]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans
    (contraction β U g m hm u))
  rw [ActualU2SpinReality.charge_eq]
  exact (norm_mul_le _ _).trans (by rw [norm_neg,BareBound.norm_J,BareBound.norm_chir,one_mul])

theorem derivative : ‖D*T‖ ≤ 1 := by
  have e : ‖D*T‖^2 ≤ 1 := by
    rw [← square _ (kinetic β U g m hm u),
      (lift β U g m hm u _ (Commute.refl D)).symm.mul_mul_mul_comm,mul_assoc]
    have d := BareBound.dirac masslessTuning U
    rw [massive_zero,show max 1 |masslessTuning|=1 by norm_num [masslessTuning]] at d
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) d).trans
      (contraction β U g m hm u))
  nlinarith

end

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.line
#print axioms XuGap.RelativeWord.gram
#print axioms XuGap.RelativeWord.reflected
#print axioms XuGap.RelativeWord.contraction
#print axioms XuGap.RelativeWord.charge_form
#print axioms XuGap.RelativeWord.massive_form
#print axioms XuGap.RelativeWord.massless_form
#print axioms XuGap.RelativeWord.derivative
