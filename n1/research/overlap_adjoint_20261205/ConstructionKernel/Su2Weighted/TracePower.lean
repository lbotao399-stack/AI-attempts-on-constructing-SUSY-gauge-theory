import Su2Weighted.TraceSum

/-! A single trace-class difference propagates through every power and through the complete binomial series. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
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

variable [NeZero n] {A B : Op n} {r : ℝ}

theorem trace_powers (ha : ‖A‖ ≤ 1023/1024) (hb : ‖B‖ ≤ 1023/1024)
    (h : TraceBound (A-B) r) (k : ℕ) :
    TraceBound (A^k-B^k) ((r/(1023/1024)) * ((k:ℝ) * (1023/1024)^k)) := by
  induction k with
  | zero => simpa using (trace_zero (I:=Slot n) (J:=Slot n))
  | succ k ih =>
    rw [pow_succ',pow_succ',
      show A*A^k-B*B^k=(A-B)*A^k+B*(A^k-B^k) by noncomm_ring]
    apply ((h.right (A^k)).add (ih.left B)).mono
    refine (add_le_add (mul_le_mul_of_nonneg_left (geom A ha k) h.nonneg)
      (mul_le_mul_of_nonneg_right hb ih.nonneg)).trans_eq ?_
    rw [pow_succ,Nat.cast_succ]
    ring

theorem trace_binomial (ha : ‖A‖ ≤ 1023/1024) (hb : ‖B‖ ≤ 1023/1024)
    (h : TraceBound (A-B) r) :
    TraceBound ((∑' k : ℕ, (signCoeff k : ℂ) • A^k) - ∑' k : ℕ, (signCoeff k : ℂ) • B^k)
      (1048576*r) := by
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1023/1024:ℝ)‖ < 1)).mul_left (r/(1023/1024))
  rw [show r / (1023 / 1024) * (1023 / 1024 / (1 - 1023/1024)^2) = 1048576*r by ring] at hg
  rw [← (binomial_sum A ha).1.tsum_sub (binomial_sum B hb).1]
  apply trace_series _ _ hg
  intro k
  dsimp only
  rw [← smul_sub]
  have ht := trace_powers ha hb h k
  apply (ht.scale (signCoeff k)).mono
  apply mul_le_of_le_one_left ht.nonneg
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (ActualU1PolarityConvergenceU01.signCoeff_nonneg _)]
  exact ActualU1PolarityConvergenceU01.signCoeff_le_one _

theorem trace_product {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {P X : Matrix I J ℂ} {Q Y : Matrix J K ℂ} {s : ℝ}
    (hp : TraceBound (P-X) r) (hq : TraceBound (Q-Y) s) :
    TraceBound (P*Q-X*Y) (r*‖Q‖ + ‖X‖*s) := by
  rw [show P*Q-X*Y=(P-X)*Q+X*(Q-Y) by rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  exact (hp.right Q).add (hq.left X)

omit [NeZero n] in
theorem trace_inverse (ha : IsUnit A) (hb : IsUnit B) (h : TraceBound (A-B) r) :
    TraceBound (A⁻¹-B⁻¹) (‖A⁻¹‖ * r * ‖B⁻¹‖) := by
  have he : A⁻¹-B⁻¹ = -(A⁻¹ * (A-B) * B⁻¹) := by
    rw [mul_sub,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),
      sub_mul,one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb),
      mul_one,neg_sub]
  rw [he]
  exact ((h.left _).right _).neg

end XuGap.Su2Construction.Weighted
end
