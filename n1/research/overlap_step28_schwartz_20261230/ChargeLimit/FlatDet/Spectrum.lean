import ChargeLimit.FlatDet.Columns

/-! One singular-value list carrying a product identity, the full quadratic size and a linear inequality for the real trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Schatten (hs)
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

open scoped ComplexOrder

theorem spectrum (F : Matrix n n ℂ) :
    ∃ (U : Matrix n n ℂ) (s : n → ℝ), star U * U = 1 ∧
      (∀ i, s i = Real.sqrt (col (F * U) i)) ∧
      (∑ i, s i ^ 2) = Pressure.size F ∧ (∏ i, s i) = ‖F.det‖ ∧
      (Matrix.trace F).re ≤ ∑ i, s i := by
  let P := Matrix.posSemidef_conjTranspose_mul_self F
  let Q := P.isHermitian
  let U := Q.eigenvectorUnitary.val
  let s := fun i => Real.sqrt (Q.eigenvalues i)
  have hu : star U * U = 1 := Q.eigenvectorUnitary.property.1
  have hv : U * star U = 1 := Q.eigenvectorUnitary.property.2
  have he : star (F*U) * (F*U) = Matrix.diagonal (RCLike.ofReal ∘ Q.eigenvalues) := by
    have ht := Q.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at ht
    change star U * (star F * F) * star (star U) = _ at ht
    rw [star_star] at ht
    rw [star_mul,← ht]
    simp only [Matrix.mul_assoc]
  have hs (i : n) : s i = Real.sqrt (col (F*U) i) := by
    apply congrArg Real.sqrt
    apply Complex.ofReal_injective
    rw [← col_eq,he,Matrix.diagonal_apply_eq]
    rfl
  have hh (i : n) : s i ^ 2 = Q.eigenvalues i := Real.sq_sqrt (P.eigenvalues_nonneg i)
  refine ⟨U,s,hu,hs,?_,?_,?_⟩
  · simp only [hh]
    rw [Pressure.size_trace,Matrix.star_eq_conjTranspose,Q.trace_eq_sum_eigenvalues]
    simp
  · have hp : 0 ≤ ∏ i, s i := Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
    apply (sq_eq_sq₀ hp (norm_nonneg _)).mp
    rw [← Finset.prod_pow]
    simp only [hh]
    have h := Q.det_eq_prod_eigenvalues
    rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    exact h.symm
  rw [← Matrix.one_mul F,← hv,← Matrix.trace_mul_cycle,Matrix.mul_assoc,
    Matrix.trace,Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => (trace_column hu _ i).trans_eq (hs i).symm

end ChargeLimit.FlatDet
