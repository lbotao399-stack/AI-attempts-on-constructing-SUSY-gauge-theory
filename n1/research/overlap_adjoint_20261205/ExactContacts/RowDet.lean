import ExactContacts.KernelCap

/-!
# Unit row bounds imply the unit determinant bound
-/

noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

theorem trace_spectrum (h : D.IsHermitian) :
    D.trace.re = ∑ i, h.eigenvalues i := by
  have t : D.trace = (Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) : Matrix I I ℂ).trace := by
    calc
      _ = _ := congrArg Matrix.trace h.spectral_theorem
      _ = _ := by rw [Matrix.trace_mul_cycle,h.eigenvectorUnitary.2.1,one_mul]
  rw [t,Matrix.trace_diagonal,Complex.re_sum]
  rfl

theorem positive_det_cap (e : D.PosSemidef) (h : D.trace.re ≤ Fintype.card I) : ‖D.det‖ ≤ 1 := by
  rw [trace_spectrum e.1] at h
  rw [e.1.det_eq_prod_eigenvalues,norm_prod]
  calc
    _ ≤ ∏ i, Real.exp (e.1.eigenvalues i - 1) := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [RCLike.norm_ofReal,abs_of_nonneg (e.eigenvalues_nonneg _)]
      simpa only [sub_add_cancel] using Real.add_one_le_exp (e.1.eigenvalues i - 1)
    _ ≤ 1 := by
      rw [←Real.exp_sum,Real.exp_le_one_iff,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,mul_one,sub_nonpos]
      exact h

def RowCap (x : I → ℂ) : Prop := (∑ i, ‖x i‖^2) ≤ 1

omit [DecidableEq I] in
theorem row_metric (D : Matrix I I ℂ) (i : I) :
    (D*Dᴴ) i i = ((∑ j, ‖D i j‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

theorem row_det (a : ∀ i, RowCap (D i)) : ‖D.det‖ ≤ 1 := by
  have e : (D*Dᴴ).trace.re ≤ Fintype.card I := by
    rw [Matrix.trace,Complex.re_sum]
    simp only [Matrix.diag_apply,row_metric,Complex.ofReal_re]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show (∑ j, ‖D i j‖^2) ≤ 1 from a i)
  have t := positive_det_cap (Matrix.posSemidef_self_mul_conjTranspose _) e
  rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star] at t
  nlinarith

end ExactContacts.Marked
