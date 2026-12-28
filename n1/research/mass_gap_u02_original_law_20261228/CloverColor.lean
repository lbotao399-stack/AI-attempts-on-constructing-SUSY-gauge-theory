import XuGap.CloverPaths

/-!
# The gauge coordinates of the physical clover and spin curvature
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01
open ActualU1AdjointAlgebraU01

theorem curvature_coordinate_sign {n : ℕ} [NeZero n] (U : Config n) (x : Site n)
    (i j : Fin 4) (a : Fin 3) : curvatureCoord U x i j a =
      traceReal (colorBasis a * clover U x i j) := by
  rw [curvatureCoord,physicalGenerator,Matrix.smul_mul,traceReal,trace_smul,
    smul_eq_mul,traceReal]
  norm_num [Complex.mul_re]
  ring

theorem adjColor_inverse_apply (u : SU2) (i j : Fin 3) :
    (ActualFiniteSU2OverlapU01.adjColor u⁻¹ i j : ℂ) =
      (ActualFiniteSU2OverlapU01.adjColor u j i : ℂ) := by
  change adMatrix u⁻¹ i j = _
  rw [adjoint_inverse]
  change star (ActualFiniteSU2OverlapU01.adjColor u j i : ℂ) = _
  simp

theorem clover_trace_rotate (u : SU2) (M : Mat2) (a : Fin 3) :
    traceReal (colorBasis a * (fundamental u * M * star (fundamental u))) =
      ∑ b : Fin 3, ActualFiniteSU2OverlapU01.adjColor u a b * traceReal (colorBasis b * M) := by
  have he := adjoint_expand u⁻¹ a
  simp only [fund_inv,star_star,adjColor_inverse_apply] at he
  rw [traceReal,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    he,Finset.sum_mul,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [Matrix.smul_mul,traceReal,Complex.mul_re]

variable {n : ℕ} [NeZero n]

theorem originalChange_curvature (G : Site n → SU2) (U : Config n) (x : Site n)
    (i j : Fin 4) (a : Fin 3) :
    curvatureCoord (originalChange G U) x i j a =
      ∑ b : Fin 3, ActualFiniteSU2OverlapU01.adjColor (G x) a b * curvatureCoord U x i j b := by
  simp only [curvature_coordinate_sign,originalChange_clover,clover_trace_rotate]

theorem originalChange_spin (G : Site n → SU2) (U : Config n) (x : Site n)
    (a : Fin 3) :
    curvatureSpin (originalChange G U) x a =
      ∑ b : Fin 3, (ActualFiniteSU2OverlapU01.adjColor (G x) a b : ℂ) • curvatureSpin U x b := by
  simp only [curvatureSpin,originalChange_curvature,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_smul,Finset.smul_sum,smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm]

end XuGap

#print axioms XuGap.curvature_coordinate_sign
#print axioms XuGap.adjColor_inverse_apply
#print axioms XuGap.clover_trace_rotate
#print axioms XuGap.originalChange_curvature
#print axioms XuGap.originalChange_spin
