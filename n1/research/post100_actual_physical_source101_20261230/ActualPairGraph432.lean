import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
noncomputable section
open scoped Matrix ComplexConjugate InnerProductSpace
namespace ActualPairGraph432

/-- Actual stationary shifted wedge column J=(1+C0)W_H.  The graph
displacement is orthogonal to the original occupied W_H columns.
No lower norm of J is assumed. -/
theorem stationary_shifted_column_norm
    {r q : Type*} [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
    (W : EuclideanSpace ℂ r →ₗ[ℂ] EuclideanSpace ℂ q)
    (C0 : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ q)
    (hW : ∀ v, ‖W v‖=‖v‖)
    (hOrth : ∀ v, ⟪W v,C0 (W v)⟫_ℂ=0) :
    ∀ v, ‖v‖≤‖W v+C0 (W v)‖ := by
  intro v
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (W v) (C0 (W v)) (hOrth v)
  rw [hW v] at he
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp only [pow_two]; rw [he]; nlinarith [sq_nonneg ‖C0 (W v)‖])

/-- The literal paired occupied plus matrix B uses the whole same
shifted graph, with F being its actual range projection. The selected
band floor on ran F is enough; the matrix B floor follows. -/
theorem stationary_plus_block_singular
    {r q : Type*} [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
    (W : EuclideanSpace ℂ r →ₗ[ℂ] EuclideanSpace ℂ q)
    (C0 F : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ q)
    (Pplus : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ r)
    (B : Matrix r r ℂ) (g : ℝ) (hg : 0 ≤ g)
    (hW : ∀ v, ‖W v‖=‖v‖)
    (hOrth : ∀ v, ⟪W v,C0 (W v)⟫_ℂ=0)
    (hRange : ∀ v, F (W v+C0 (W v))=W v+C0 (W v))
    (hGap : ∀ z, F z=z → g*‖z‖≤‖Pplus z‖)
    (hB : ∀ v, Matrix.toEuclideanLin B v=Pplus (W v+C0 (W v))) :
    ∀ v, g*‖v‖≤‖Matrix.toEuclideanLin B v‖ := by
  intro v
  rw [hB]
  calc
    _≤g*‖W v+C0 (W v)‖ :=
      mul_le_mul_of_nonneg_left (stationary_shifted_column_norm W C0 hW hOrth v) hg
    _≤_:=hGap _ (hRange v)

end ActualPairGraph432
#print axioms ActualPairGraph432.stationary_shifted_column_norm
#print axioms ActualPairGraph432.stationary_plus_block_singular

