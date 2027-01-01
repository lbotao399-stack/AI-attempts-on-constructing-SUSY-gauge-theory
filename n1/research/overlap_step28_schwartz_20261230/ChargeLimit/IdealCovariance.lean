import ChargeLimit.IdealProduct

/-! Move a factor across a covariance without an inverse norm or a volume factor. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Schatten

open Matrix
variable {n : Type} [Fintype n] {A B : Matrix n n ℂ}

open scoped MatrixOrder ComplexOrder
variable [DecidableEq n] {G : Matrix n n ℂ}

theorem insert (A : Matrix n n ℂ) (h : Commute (G * star G) B) :
    hs (A * B * G) ≤ hs (A * G) * ‖B‖ := by
  let W := CFC.sqrt (G * star G)
  have he : G * star G = W * star W := by
    have ha : IsSelfAdjoint W := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    rw [ha.star_eq]
    exact (CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg _)).symm
  have hc : Commute W B := by rw [show W = _ from CFC.sqrt_eq_cfc]; exact h.cfc_nnreal _
  rw [same (A*B) he,same A he,Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc]
  exact right _ _

theorem sandwich (A Y : Matrix n n ℂ) (h : Commute (G * star G) B) :
    hs (A * (B * G * Y)) ≤ hs (A * G) * (‖B‖ * ‖Y‖) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_assoc]
  exact (right _ _).trans (mul_le_mul_of_nonneg_right (insert _ h) (norm_nonneg _))

end ChargeLimit.Schatten
