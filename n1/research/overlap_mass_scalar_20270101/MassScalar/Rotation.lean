import MassScalar.Clifford

/-! Invariance is a bilinear congruence, including the two square roots in the turn matrix. -/

noncomputable section

open Filter Topology Set Function
open Matrix LatticeGap Recon.Quarter XuGap.ActualFiniteSU2OverlapU01
namespace MassScalar

theorem spin_form {ρ σ : Fin 4} (h : ρ ≠ σ) :
    (spinT ρ σ)ᵀ * form * spinT ρ σ = form := by
  have s : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [spinT, transpose_smul, smul_mul_assoc, smul_mul_smul_comm, s, transpose_sub,
    transpose_one, sub_mul, one_mul, skew_plane h, sub_neg_eq_add, add_mul, mul_sub,
    mul_sub, mul_one, mul_one, Matrix.mul_assoc, gg_sq h, mul_neg, mul_one]
  module

end MassScalar

#print axioms MassScalar.spin_form
