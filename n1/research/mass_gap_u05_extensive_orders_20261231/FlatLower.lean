import LinkVolume.FlatSkew

/-! The flat Majorana reference has a polynomial lower singular-value estimate in Hilbert-Schmidt norm. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical

omit [NeZero n] in
theorem normal_test (a : star A*A = A*star A) (T : Op n) :
    squareSum ((A-star A)*T) ≤ 4*squareSum (A*T) := by
  have e : squareSum (A*T) = squareSum (star A*T) := by
    simp only [squareSum,star_mul,star_star,← mul_assoc]
    rw [mul_assoc _ (star A) A,a,mul_assoc _ A (star A)]
  rw [sub_mul]
  have h := squareSum_parallelogram (A*T) (star A*T)
  rw [← e] at h
  linarith [squareSum_nn (A*T+star A*T)]

omit [NeZero n] in
theorem scale16 (A : Op n) : squareSum ((16:ℂ) • A) = 256*squareSum A := by
  simp only [squareSum_entries,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    Finset.mul_sum]
  norm_num

theorem flat_lower (g : Geometry) (T : Op g.n) :
    squareSum T ≤ (32*(g.n:ℝ))^2 * squareSum (overlap (identityConfig g.n) * T) := by
  let U := identityConfig g.n
  let B := binMatrix (slack (wilsonH U))
  have h : gaugeDensity 0 U ≠ 0 := (identity_gauge_positive 0).ne'
  obtain ⟨A,e,r⟩ := binom_inverse h
  have hw : squareSum T ≤ squareSum (B*T) := by
    have w := squareSum_product A (B*T)
    rw [← mul_assoc,show A*B = 1 from e,one_mul] at w
    exact w.trans (mul_le_of_le_one_left (squareSum_nn _)
      (pow_le_one₀ (norm_nonneg _) r))
  have l := flat_cost g (B*T)
  rw [← mul_assoc,show kinetic g.n * B = _ from flat_skew,
    smul_mul_assoc,scale16] at l
  apply (hw.trans l).trans
  have a := normal_test (actual_overlap_normal 0 U h) T
  calc
    _ ≤ (g.n:ℝ)^2 * (256*(4*squareSum (overlap U * T))) := by gcongr
    _ = _ := by dsimp [U]; ring

#print axioms LinkVolume.normal_test
#print axioms LinkVolume.scale16
#print axioms LinkVolume.flat_lower

end LinkVolume
end
