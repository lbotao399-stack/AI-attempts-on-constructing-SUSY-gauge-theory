import ChargeLimit.IdealCauchy

/-! Hilbert-Schmidt ideal estimates and invariance under replacement of a right factor with equal covariance. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Schatten

open Matrix
variable {n : Type} [Fintype n] {A B : Matrix n n ℂ}

variable [DecidableEq n]

lemma left (A B : Matrix n n ℂ) : hs (A * B) ≤ ‖A‖ * hs B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (nonneg _))
  rw [mul_pow,square,square]
  exact Pressure.mul_bound A B

lemma right (A B : Matrix n n ℂ) : hs (A * B) ≤ hs A * ‖B‖ := by
  rw [← adjoint,star_mul,mul_comm,← norm_star B,← adjoint A]
  exact left _ _

omit [DecidableEq n] in
lemma same {G H : Matrix n n ℂ} (A : Matrix n n ℂ) (h : G * star G = H * star H) :
    hs (A * G) = hs (A * H) := by
  apply (sq_eq_sq₀ (nonneg _) (nonneg _)).mp
  rw [square,square,Pressure.size_trace,Pressure.size_trace,
    Matrix.trace_mul_comm,Matrix.trace_mul_comm (star (A * H)),star_mul,star_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A G,Matrix.mul_assoc A H,h]

omit [DecidableEq n] in
lemma each (A : Matrix n n ℂ) (p q : n) : ‖A p q‖ ≤ hs A := by
  refine le_of_sq_le_sq ?_ (nonneg _)
  rw [rows]
  exact (Finset.single_le_sum (f:=fun j => ‖A p j‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ q)).trans
    (Finset.single_le_sum (f:=fun i => ∑ j, ‖A i j‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p))

end ChargeLimit.Schatten
