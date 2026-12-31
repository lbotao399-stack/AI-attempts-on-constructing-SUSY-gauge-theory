import ChargeLimit.BornMassless

/-! Both contractions of the massless spin line vanish off zero. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube
variable {x : Space} {μ i k : Fin 4}

lemma symmetric (x : Space) (i k : Fin 4) :
    H x i k = H x k i := by
  have h : delta i k = delta k i := by simp [delta,eq_comm]
  rw [H,H,h]
  ring

lemma spin_left (hx : x ≠ 0) :
    ∑ μ, gamma μ * fderiv ℝ spinLine x (unit μ) =
      ∑ μ, ∑ i, H x μ i • (gamma μ * gamma i) := by
  simp only [spin_deriv hx,Matrix.mul_sum,Matrix.mul_smul]

lemma spin_right (hx : x ≠ 0) :
    ∑ μ, fderiv ℝ spinLine x (unit μ) * gamma μ =
      ∑ μ, ∑ i, H x μ i • (gamma μ * gamma i) := by
  simp only [spin_deriv hx,Matrix.sum_mul,Matrix.smul_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symmetric x j i]

theorem dirac (hx : x ≠ 0) :
    ∑ μ, gamma μ * fderiv ℝ spinLine x (unit μ) = 0 ∧
    ∑ μ, fderiv ℝ spinLine x (unit μ) * gamma μ = 0 := by
  have he : (∑ μ, gamma μ * fderiv ℝ spinLine x (unit μ)) +
      (∑ μ, fderiv ℝ spinLine x (unit μ) * gamma μ) = 0 := by
    simp only [spin_deriv hx,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,
      ← Finset.sum_add_distrib,← smul_add,clifford,smul_ite,smul_zero]
    simp [← Finset.sum_smul,trace_H hx]
  rw [spin_left hx,spin_right hx] at *
  rw [← two_smul ℂ] at he
  exact ⟨(smul_eq_zero.mp he).resolve_left (by norm_num),
    (smul_eq_zero.mp he).resolve_left (by norm_num)⟩

end ChargeLimit.Born
