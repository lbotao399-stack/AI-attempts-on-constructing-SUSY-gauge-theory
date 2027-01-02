import Su2Scalar.Exponential

/-! The spin reality operation commutes with the inverse. Every closed product then has real trace. This fixes the logarithm without crossing a gauge component. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] (J : SpinSwap I)

def partner (A : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => J.coeff i * J.coeff j * conj (A (J.flip i) (J.flip j))

omit [DecidableEq I] [Fintype I] in
theorem partner_eq {A : Matrix I I ℂ} : J.fixed A ↔ partner J A = A := by
  constructor
  · intro h
    ext i j
    have hh := congrArg (starRingEnd ℂ) (h i j)
    simpa only [partner,Matrix.of_apply,map_mul,J.real,starRingEnd_apply,star_star] using hh.symm
  intro h i j
  have hh := congrArg (starRingEnd ℂ) (congrFun (congrFun h i) j)
  simpa only [partner,Matrix.of_apply,map_mul,J.real,starRingEnd_apply,star_star] using hh.symm

omit [DecidableEq I] in
theorem partner_mul (A B : Matrix I I ℂ) : partner J (A*B) = partner J A * partner J B := by
  ext i j
  simp only [partner,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul]
  conv_lhs => rw [← Equiv.sum_comp J.flip]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs => rw [← one_mul (J.coeff i * _ * _),← J.square k]
  ring

theorem fixed_inverse {A : Matrix I I ℂ} (h : J.fixed A) (ha : IsUnit A) : J.fixed A⁻¹ := by
  apply (partner_eq J).mpr
  apply ha.mul_right_cancel
  have hh := partner_mul J A⁻¹ A
  rw [(partner_eq J).mp h,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),
    (partner_eq J).mp J.fixed_one] at hh
  exact hh.symm.trans (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha)).symm

omit [DecidableEq I] in
theorem fixed_trace {A : Matrix I I ℂ} (h : J.fixed A) : conj A.trace = A.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,map_sum]
  conv_rhs => rw [← Equiv.sum_comp J.flip]
  exact Finset.sum_congr rfl fun i _ => by rw [h,J.square,one_mul]

theorem fixed_log {A : Matrix I I ℂ} (h : J.fixed A) : conj (series A 1) = series A 1 := by
  rw [series,Complex.conj_tsum]
  apply tsum_congr
  intro k
  simp only [logTerm,map_mul,map_pow,map_one,map_div₀,map_add,map_natCast,
    fixed_trace J (J.fixed_pow h (k+1))]

end XuGap.Su2Construction.Scalar
end
