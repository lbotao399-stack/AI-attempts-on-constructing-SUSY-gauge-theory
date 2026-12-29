import ResidualLaw.SeaInverse

/-! Both orders of the hermitian part of the physical centered
inverse follow from the overlap circle and the actual inverse. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

include h in
theorem sea_cross (m : ℝ) :
    (1 - overlap U) * star (massive U m) + massive U m * star (1 - overlap U) =
      ((2:ℂ)*m) • ((1-overlap U)*star (1-overlap U)) := by
  simp only [massive,star_add,star_smul,star_one,Complex.ofReal_sub,Complex.ofReal_one,
    star_sub,show star (m:ℂ) = (m:ℂ) from Complex.conj_ofReal m,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one,
    ← actual_overlap_normal β U h,actual_overlap_circle β U h]
  module

include h hm hm1 in
theorem sea_hermitian :
    sea_K U m + star (sea_K U m) = ((2:ℂ)*m) • (sea_K U m * star (sea_K U m)) := by
  let D := massive U m
  let K := sea_K U m
  have h1 : D⁻¹ * D = 1 := (sea_inverse_pair β U h hm hm1).1
  have h2 : star D * star D⁻¹ = 1 := by rw [← star_mul,h1,star_one]
  have cancel (Z : Op n) : D⁻¹ * (D * Z * star D) * star D⁻¹ = Z := by
    rw [← mul_assoc,← mul_assoc,h1,one_mul,mul_assoc,h2,mul_one]
  have e : D * K = 1 - overlap U := sea_K_left β U h hm hm1
  have es : star K * star D = star (1-overlap U) := by rw [← star_mul,e]
  have step : D * (K + star K) * star D =
      D * (((2:ℂ)*m) • (K * star K)) * star D := by
    rw [mul_add,add_mul,mul_assoc D (star K),es,e,mul_smul_comm,smul_mul_assoc,
      ← mul_assoc D K,e,mul_assoc _ (star K),es]
    exact sea_cross β U h m
  exact (cancel _).symm.trans ((congrArg (fun Z => D⁻¹ * Z * star D⁻¹) step).trans (cancel _))

include h hm hm1 in
theorem sea_K_normal : star (sea_K U m) * sea_K U m = sea_K U m * star (sea_K U m) := by
  let t : ℂ := 2*m
  let K := sea_K U m
  have ht : t ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hm.ne')
  have expand (X Y : Op n) : (1 - t • X) * (1 - t • Y) =
      1 - t • (X + Y - t • (X*Y)) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,mul_smul_comm]
    module
  have e : K + star K = t • (K * star K) := sea_hermitian β U h hm hm1
  have u : (1 - t • K) * (1 - t • star K) = 1 := by
    rw [expand,e,sub_self,smul_zero,sub_zero]
  have v := Matrix.mul_eq_one_comm.mp u
  rw [expand,add_comm (star K),e,sub_eq_self] at v
  exact (smul_right_injective _ ht (sub_eq_zero.mp ((smul_eq_zero.mp v).resolve_left ht))).symm

#print axioms XuGap.sea_cross
#print axioms XuGap.sea_hermitian
#print axioms XuGap.sea_K_normal
end XuGap
