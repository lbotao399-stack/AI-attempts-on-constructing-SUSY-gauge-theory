import WindowLog.Diagonal

/-! Factor C as X* X. Conjugation by X turns the negative physical defect into a Hermitian matrix. Preserve powers, determinant and spectrum before estimating the logarithmic series. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

section
open scoped Matrix.Norms.L2Operator MatrixOrder

theorem hermitian_copy (p : A.PosDef) (q : C.PosDef) :
    ∃ X : (Matrix G G ℝ)ˣ, (X.val * (1-A*C) * (X⁻¹).val).IsHermitian := by
  obtain ⟨Z,r⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp q.posSemidef.nonneg
  have unit : IsUnit Z := isUnit_of_mul_isUnit_right (r ▸ q.isUnit : IsUnit (star Z * Z))
  obtain ⟨X,rfl⟩ := unit
  refine ⟨X,?_⟩
  have e : X.val * (1-A*C) * (X⁻¹).val = 1 - X.val * A * (X.val : Matrix G G ℝ)ᴴ := by
    rw [r,mul_sub,mul_one,sub_mul,Units.mul_inv]
    simp only [star_eq_conjTranspose,mul_assoc,Units.mul_inv,mul_one]
  rw [e]
  exact isHermitian_one.sub (p.posSemidef.mul_mul_conjTranspose_same _).isHermitian

end

theorem conjugate_trace (X : (Matrix G G ℝ)ˣ) (H : Matrix G G ℝ) (n : ℕ) :
    trace ((X.val * H * (X⁻¹).val)^n) = trace (H^n) := by
  rw [Units.conj_pow,trace_mul_cycle,Units.inv_mul,one_mul]

theorem conjugate_det (X : (Matrix G G ℝ)ˣ) (H : Matrix G G ℝ) :
    (1-X.val * H * (X⁻¹).val).det = (1-H).det := by
  have e : 1-X.val * H * (X⁻¹).val = X.val * (1-H) * (X⁻¹).val := by
    rw [mul_sub,mul_one,sub_mul,Units.mul_inv]
  rw [e,det_mul,det_mul,mul_right_comm,← det_mul,Units.mul_inv,det_one,one_mul]

theorem log_trace (p : A.PosDef) (q : C.PosDef) (small : ‖A*C-1‖ < 1) :
    HasSum (fun n : ℕ => trace ((1-A*C)^(n+1)) / ((n:ℝ)+1)) (-Real.log (A*C).det) := by
  obtain ⟨X,h⟩ := hermitian_copy p q
  have s (i : G) : |h.eigenvalues i| < 1 := by
    letI : Nonempty G := ⟨i⟩
    have a := h.eigenvalues_mem_spectrum_real i
    rw [spectrum.units_conjugate] at a
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem a).trans_lt (by rwa [norm_sub_rev])
  simpa only [conjugate_trace,conjugate_det,sub_sub_cancel] using hermitian_series h s

theorem covariance_det (p : A.PosDef) (q : C.PosDef) (small : ‖A*C-1‖ < 1) :
    HasSum (fun n : ℕ => (-1:ℝ)^n / ((n:ℝ)+1) * trace ((A*C-1)^(n+1)))
      (Real.log C.det + Real.log A.det) := by
  have k := (log_trace p q small).neg
  rw [det_mul,Real.log_mul p.det_pos.ne' q.det_pos.ne',neg_neg,add_comm] at k
  refine k.congr_fun fun n => ?_
  rw [show 1-A*C = -(A*C-1) by rw [neg_sub],← neg_one_smul ℝ (A*C-1),smul_pow,trace_smul,pow_succ (-(1:ℝ))]
  simp only [smul_eq_mul]
  ring

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.hermitian_copy
#print axioms XuGap.WindowLog.conjugate_trace
#print axioms XuGap.WindowLog.conjugate_det
#print axioms XuGap.WindowLog.log_trace
#print axioms XuGap.WindowLog.covariance_det
