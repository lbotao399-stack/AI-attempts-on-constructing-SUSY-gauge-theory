import Su2Mass.MassSpectrum

/-! Fourth powers remove the two square roots exactly. The unit mass orientation and the actual signed Pfaffian are used before passing to the real product. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

open ActualU2GWAlgebra ActualD01NativeInverse ActualD01SpectralProjection
open ActualU1PolaritySpectralU01
variable [NeZero n] {U : Config n} {β : ℝ}

theorem charge_det_one (e : Even n) : (charge (n:=n)).det = 1 := by
  have he := pfaffian_square _ (slot_even n) (skew_lifted_charge n)
  rw [order_det,charge_orientation e,one_pow] at he
  exact he.symm

theorem vacuum_squared (e : Even n) (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    vacuum U m ^ 2 = (massive U m).det := by
  rw [vacuum,pfaffian_square _ (slot_even n) (skew_majorana β U m ha),order_det,
    majoranaMatrix,Matrix.det_mul,charge_det_one e,one_mul]

theorem determinant_energy (e : Even n) (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    (star (massive U m) * massive U m).det = ((vacuum U m).re:ℂ)^4 := by
  rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,← vacuum_squared e ha,
    star_pow,Complex.star_def,vacuum_real β U m e ha,
    Complex.conj_eq_iff_re.mp (vacuum_real β U m e ha)]
  ring

omit [NeZero n] in
theorem spec_determinant (V : Op n) (h : V * star V = 1) (d : Slot n → ℝ) :
    (spec V d).det = ((∏ i, d i : ℝ):ℂ) := by
  have hv := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hv
  rw [spec,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_right_comm,hv,one_mul,
    Complex.ofReal_prod]

theorem vacuum_product (e : Even n) (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    (vacuum U m).re^4 = ∏ i, (energyEigen U i + m^2 * (1-energyEigen U i)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← determinant_energy e ha,squared_spectrum ha,
    spec_determinant _ (energyFrame_unitary_right U)]
  rfl

end XuGap.Su2Construction
end
