import XuGap.SeaPropagator

/-!
# Matching the two Gram matrices and the physical adjoint

The positive-mass identity first gives G*G. To identify a row norm
we also need GG*. Use chirality and cancel only the nonzero mass.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

theorem reflected_real {I : Type} [Fintype I] [DecidableEq I]
    (J G : Matrix I I ℂ) {c : ℂ} (hj : J*J = 1)
    (h : star G * J = J * G) (e : G + star G = c • (star G * G)) :
    G + star G = c • (G * star G) := by
  have k : J * star G = G * J := by
    calc
      _ = J * (star G * J) * J := by rw [mul_assoc,mul_assoc,hj,mul_one]
      _ = _ := by rw [h,← mul_assoc,hj,one_mul]
  have a := congrArg (fun A : Matrix I I ℂ => J * A * J) e
  dsimp only at a
  rw [mul_add,add_mul,← h,k,mul_assoc,mul_assoc G,hj,mul_one,mul_one,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc,← mul_assoc J,k,
    mul_assoc G,← h,mul_assoc G,mul_assoc (star G),hj,mul_one,add_comm] at a
  exact a

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m)

include ha hm

theorem green_chir :
    star (green U m) * chir = chir * green U m := by
  have hz : star (massive U m) * chir = chir * massive U m := by
    have h := hermitian_mass β U m ha
    rwa [star_mul,chir_star] at h
  have hv : star (1-overlap U) * chir = chir * (1-overlap U) := by
    have h := axial_star U β ha
    rwa [axialQ,star_mul,chir_star] at h
  apply (massive_unit β U m ha hm).mul_right_cancel
  rw [mul_assoc,← hz,← mul_assoc,← star_mul,green_left U ha hm,hv,
    mul_assoc,green_right U ha hm]

theorem green_real_row :
    green U m + star (green U m) = ((2:ℂ)*m) • (green U m * star (green U m)) :=
  reflected_real chir (green U m) chir_sq (green_chir U ha hm) (green_real U ha hm)

theorem normal_green : star (green U m) * green U m = green U m * star (green U m) := by
  apply smul_right_injective _ (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num)
    (Complex.ofReal_ne_zero.mpr hm.ne'))
  exact (green_real U ha hm).symm.trans (green_real_row U ha hm)

#print axioms XuGap.Measured.Sea.reflected_real
#print axioms XuGap.Measured.Sea.green_chir
#print axioms XuGap.Measured.Sea.green_real_row
#print axioms XuGap.Measured.Sea.normal_green

end XuGap.Measured.Sea
