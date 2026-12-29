import XuGap.OriginalU05WickWitness851
open Matrix
namespace XuGap.NativeSchwartz
noncomputable section
theorem originalU05WickExteriorTrace851 {n : Type*} [Fintype n] [DecidableEq n]
    (B G : Matrix n n ℂ) (lam : ℂ)
    (hB : B.det ≠ 0) (hG : G.det ≠ 0)
    (hPair : Bᵀ*G*B = lam • G) :
    B.trace = lam*(B⁻¹).trace := by
  have hb := isUnit_iff_ne_zero.mpr hB
  have hg := isUnit_iff_ne_zero.mpr hG
  have h : Bᵀ = (lam • G)*B⁻¹*G⁻¹ := by
    rw [←hPair,Matrix.mul_assoc (Bᵀ*G) B B⁻¹,Matrix.mul_nonsing_inv _ hb,Matrix.mul_one,
      Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hg,Matrix.mul_one]
  calc
    B.trace = (Bᵀ).trace := (Matrix.trace_transpose B).symm
    _ = ((lam • G)*B⁻¹*G⁻¹).trace := by rw [h]
    _ = lam * (G*B⁻¹*G⁻¹).trace := by rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    _ = lam*(B⁻¹).trace := by
      rw [Matrix.trace_mul_comm (G*B⁻¹) G⁻¹,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hg,Matrix.one_mul]
theorem originalU05WickExteriorDefect851 (B G : Matrix (Fin 6) (Fin 6) ℂ) (lam : ℂ)
    (hB : B.det ≠ 0) (hG : G.det ≠ 0)
    (hPair : Bᵀ*G*B = lam • G) (hdet : B.det = lam^3) :
    originalU05WickDefect851 B = 0 :=
  originalU05WickConformalInvariant851 B lam (originalU05WickExteriorTrace851 B G lam hB hG hPair) hdet
#print axioms originalU05WickExteriorTrace851
#print axioms originalU05WickExteriorDefect851
end
end XuGap.NativeSchwartz
