import OrderedLinks.Actual

/-! A Hermitian diagonalization computes both the power traces and the determinant of one minus the matrix. No symmetry of the unsymmetrized product is used. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

theorem spectral (h : H.IsHermitian) :
    H = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal h.eigenvalues) := by
  simpa only [RCLike.ofReal_real_eq_id,Function.id_comp] using h.spectral_theorem

theorem trace_power (h : H.IsHermitian) (n : ℕ) :
    trace (H^n) = ∑ i, h.eigenvalues i ^ n := by
  have e : H^n = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
      (diagonal (h.eigenvalues ^ n)) := by
    rw [← diagonal_pow,map_pow,← spectral h]
  rw [e,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,
    one_mul,trace_diagonal]
  rfl

theorem det_conj (R : unitary (Matrix G G ℝ)) (A : Matrix G G ℝ) :
    (Unitary.conjStarAlgAut ℝ _ R A).det = A.det := by
  rw [Unitary.conjStarAlgAut_apply,det_mul,det_mul,mul_right_comm,← det_mul,
    ← Unitary.coe_star,Unitary.coe_mul_star_self,det_one,one_mul]

theorem det_difference (h : H.IsHermitian) :
    (1-H).det = ∏ i, (1-h.eigenvalues i) := by
  have e : 1-H = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
      (diagonal (fun i => 1-h.eigenvalues i)) := by
    rw [← diagonal_sub,diagonal_one,map_sub,map_one,← spectral h]
  rw [e,det_conj,det_diagonal]

theorem hermitian_series (h : H.IsHermitian) (s : ∀ i, |h.eigenvalues i| < 1) :
    HasSum (fun n : ℕ => trace (H^(n+1)) / (n+1)) (-Real.log (1-H).det) := by
  have e (i : G) (_ : i ∈ Finset.univ) := Real.hasSum_pow_div_log_of_abs_lt_one (s i)
  have b (i : G) (_ : i ∈ Finset.univ) : 1 - h.eigenvalues i ≠ 0 :=
    (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (s i))).ne'
  simp_rw [trace_power h,Finset.sum_div,det_difference h,Real.log_prod b,← Finset.sum_neg_distrib]
  exact hasSum_sum e

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.spectral
#print axioms XuGap.WindowLog.trace_power
#print axioms XuGap.WindowLog.det_conj
#print axioms XuGap.WindowLog.det_difference
#print axioms XuGap.WindowLog.hermitian_series
