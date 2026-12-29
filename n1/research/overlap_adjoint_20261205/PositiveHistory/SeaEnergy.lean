import SeaNorm

/-! Exact massive row energy, including the zero eigenspace. -/

noncomputable section
open scoped Matrix
open Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU2GWAlgebra XuGap.ActualU2AdmittedSkew
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1200000

variable {n : ℕ}

theorem row_scalar (x : Slot n → ℂ) (A : Op n) (z : ℂ) :
    x ᵥ* (z • A) = z • (x ᵥ* A) := by
  funext i
  simp only [Matrix.vecMul,dotProduct,Matrix.smul_apply,Pi.smul_apply,
    Finset.smul_sum,mul_smul_comm]

variable [NeZero n] (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0)
include ha

theorem mass_normal :
    star (massive U m) * massive U m = massive U m * star (massive U m) := by
  unfold massive
  rw [star_add,star_smul,star_smul,star_one,show star (m:ℂ)=(m:ℂ) by simp,
    show star ((1-m:ℝ):ℂ)=((1-m:ℝ):ℂ) by simp]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,
    actual_overlap_normal β U ha]
  module

theorem row_energy (x : Slot n → ℂ) :
    rowSize (x ᵥ* massive U m)^2 = m^2 * rowSize x^2 +
      (1-m^2) * rowSize (x ᵥ* overlap U)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,size_matrix,
    ← mass_normal β m U ha,mass_square β m U ha,inverseEnergy,actual_overlap_normal β U ha,
    Matrix.vecMul_add,row_scalar,row_scalar,Matrix.vecMul_one,add_dotProduct,
    smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,size_square x,
    size_matrix x (overlap U)]

theorem disjoint_energy (x : Slot n → ℂ) :
    rowSize (x ᵥ* (1 - overlap U))^2 + rowSize (x ᵥ* overlap U)^2 = rowSize x^2 := by
  have h : (1-overlap U) * star (1-overlap U) + overlap U * star (overlap U) = 1 := by
    rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one]
    simp only [← actual_overlap_normal β U ha,actual_overlap_circle β U ha]
    module
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,size_matrix,size_matrix,← add_dotProduct,← Matrix.vecMul_add,
    h,Matrix.vecMul_one,size_square]

variable (hm : 0 < m)
include hm

theorem inverse_row_energy (v : Slot n → ℂ) :
    rowSize v^2 = m^2 * rowSize (v ᵥ* (massive U m)⁻¹)^2 +
      (1-m^2) * rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* overlap U)^2 := by
  have h := row_energy β m U ha (v ᵥ* (massive U m)⁻¹)
  rw [Matrix.vecMul_vecMul,(inverse_two_sided _ (massive_unit β U m ha hm)).1,
    Matrix.vecMul_one] at h
  exact h

theorem inverse_cap (hm' : m ≤ 1) (v : Slot n → ℂ) :
    rowSize (v ᵥ* (massive U m)⁻¹) ≤ rowSize v / m := by
  apply (le_div_iff₀ hm).mpr
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [inverse_row_energy β m U ha hm v,mul_pow,mul_comm _ (m^2)]
  exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem raw_cap (hm' : m ≤ 1) (v u : Slot n → ℂ) :
    (∑ c ∈ heights U, ‖binPair U m c v u‖) ≤ rowSize v * rowSize u / m := by
  refine (raw_price β m U ha hm v u).trans ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (inverse_cap β m U ha hm hm' _) (size_nonneg _)

theorem raw_skew (v u : Slot n → ℂ) :
    rawPair U m v u = -rawPair U m u v := by
  let A := majoranaMatrix U m
  let Q := (massive U m)⁻¹ * (-charge)
  have hs : Aᵀ = -A := actual_majorana_skew β U ha m
  have h : Q * A = 1 := by
    unfold Q A majoranaMatrix
    rw [← mul_assoc,mul_assoc (massive U m)⁻¹,charge_inverse,mul_one]
    exact (inverse_two_sided _ (massive_unit β U m ha hm)).1
  have hi : A * Qᵀ = -1 := by
    have e := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul,hs,neg_mul,Matrix.transpose_one,neg_eq_iff_eq_neg] at e
    exact e
  have ht : Qᵀ = -Q := by
    calc
      _ = Q * A * Qᵀ := by rw [h,one_mul]
      _ = _ := by rw [mul_assoc,hi,mul_neg,mul_one]
  change (v ᵥ* Q) ⬝ᵥ u = -((u ᵥ* Q) ⬝ᵥ v)
  rw [← Matrix.mulVec_transpose,dotProduct_comm,Matrix.dotProduct_mulVec,ht,
    Matrix.vecMul_neg,neg_dotProduct]

theorem bin_skew (c : ℝ) (v u : Slot n → ℂ) :
    binPair U m c v u = -binPair U m c u v := by
  rw [binPair,raw_skew β m U ha hm,endpoint_change β m U ha hm]
  rfl

theorem raw_change (v u v' u' : Slot n → ℂ) :
    (∑ c ∈ heights U, ‖binPair U m c v u - binPair U m c v' u'‖) ≤
    rowSize ((v-v') ᵥ* (massive U m)⁻¹) * rowSize u +
    rowSize ((u-u') ᵥ* (massive U m)⁻¹) * rowSize v' := by
  refine le_trans ?_ (add_le_add (raw_price β m U ha hm (v-v') u)
    (raw_price β m U ha hm (u-u') v'))
  rw [← Finset.sum_add_distrib]
  apply sum_le_sum
  intro c _
  have e (x y z : Slot n → ℂ) :
      binPair U m c (x-y) z = binPair U m c x z - binPair U m c y z := by
    simp only [binPair,rawPair,Matrix.sub_vecMul,sub_dotProduct]
  rw [e,e,bin_skew β m U ha hm c u v',bin_skew β m U ha hm c u' v',
    neg_sub_neg,norm_sub_rev (binPair U m c v' u')]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

#print axioms XuGap.PositiveHistory.row_scalar
#print axioms XuGap.PositiveHistory.mass_normal
#print axioms XuGap.PositiveHistory.row_energy
#print axioms XuGap.PositiveHistory.disjoint_energy
#print axioms XuGap.PositiveHistory.inverse_row_energy
#print axioms XuGap.PositiveHistory.inverse_cap
#print axioms XuGap.PositiveHistory.raw_cap
#print axioms XuGap.PositiveHistory.raw_skew
#print axioms XuGap.PositiveHistory.bin_skew
#print axioms XuGap.PositiveHistory.raw_change

end XuGap.PositiveHistory
