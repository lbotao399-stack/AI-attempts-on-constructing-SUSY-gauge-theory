import XuGap.ActualU2VacuumSign
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The square of the ordered Majorana coefficient at *each* admitted
field. The change of basis is the real branch of the binomial series
already used to orient the massless law. No cancellation of the
massless coefficient is made. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial
  ActualU2AdmittedSkew ActualU2GWAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)

theorem sea_square (h : gaugeDensity β U ≠ 0) (m : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) :
    (vacuum U m)^2 = (massive U m).det *
      (pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n))))^2 := by
  let Z : Op n := ((1-m:ℝ):ℂ) • (1-overlap U)
  have hz : ‖Z‖ < 1 := by
    dsimp [Z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (overlap_complement_norm β U h)
      (sub_nonneg.mpr hm1)) ?_
    linarith
  have he : massive U m = 1-Z := by
    dsimp [massive,Z]
    module
  have hc : Zᵀ*charge=charge*Z := by
    have a := actual_massive_charge_bilinear β U h m
    rw [he,Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,one_mul,mul_one] at a
    exact sub_right_inj.mp a
  have b := pf_congr_even (slotCount_even n) (orderedMatrix (majoranaMatrix U m))
    (orderedMatrix (binMatrix Z))
  rw [←ordered_transpose,←ordered_mul,←ordered_mul,majoranaMatrix,he,
    binMatrix_congr_to_C charge Z hz hc,←he] at b
  have bt : (orderedMatrix (binMatrix Z)).det = (binMatrix Z).det :=
    Matrix.det_reindex_self (slotOrder n) _
  rw [bt] at b
  have d := congrArg Matrix.det (binMatrix_square_mul Z hz)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one,←he] at d
  rw [b,mul_pow,← mul_assoc, sq (binMatrix Z).det,mul_comm (massive U m).det,d,one_mul]
  rfl

theorem sea_normal (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (massive U m) * massive U m =
    star (overlap U) * overlap U +
      ((m : ℂ)^2) • (1 - star (overlap U) * overlap U) := by
  simp only [massive,star_add,star_smul,star_one,Complex.ofReal_sub,Complex.ofReal_one,
    star_sub,show star (m:ℂ) = (m:ℂ) from Complex.conj_ofReal m,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,actual_overlap_circle β U h]
  module

theorem sea_complement (h : gaugeDensity β U ≠ 0) :
    star (1 - overlap U) * (1 - overlap U) = 1 - star (overlap U) * overlap U := by
  rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,actual_overlap_circle β U h]
  module

#print axioms XuGap.sea_square
#print axioms XuGap.sea_normal
#print axioms XuGap.sea_complement
end XuGap
