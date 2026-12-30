import Paper.DoubleIntegral
import Paper.Mass
import Paper.Bilinear

/-! # Uniform bound on every ordered gluino word before gauge integration

All constants are one. No inverse of the physical kinetic matrix and no
factor depending on the number of lattice sites occurs. -/

namespace Paper.Berezin
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem determinant_le_one (A : Matrix n n ℂ) (h : ‖A‖ ≤ 1) : ‖det A‖ ≤ 1 := by
  cases isEmpty_or_nonempty n with
  | inl i => rw [det_isEmpty,norm_one]
  | inr i =>
    have t := isHermitian_conjTranspose_mul_self A
    have e : ‖det (Aᴴ*A)‖ ≤ 1 := by
      rw [t.det_eq_prod_eigenvalues,norm_prod]
      apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
      intro j _
      rw [RCLike.norm_ofReal,← Real.norm_eq_abs]
      refine (spectrum.norm_le_norm_of_mem (t.eigenvalues_mem_spectrum_real j)).trans ?_
      rw [l2_opNorm_conjTranspose_mul_self]
      exact mul_le_one₀ h (norm_nonneg _) h
    rw [det_mul,det_conjTranspose,norm_mul,norm_star] at e
    nlinarith

lemma coordinate_norm (A : Matrix n n ℂ) (f : m → n) (hf : Function.Injective f)
    (h : ‖A‖ ≤ 1) : ‖A.submatrix f f‖ ≤ 1 := by
  cases isEmpty_or_nonempty m with
  | inl i =>
    rw [show A.submatrix f f=0 from Subsingleton.elim _ _,norm_zero]
    exact zero_le_one
  | inr i =>
    let E : Matrix n m ℂ := Matrix.of fun p j => if f j=p then 1 else 0
    have u : Eᴴ * E=1 := by
      ext j k
      simp [Matrix.mul_apply,E,Matrix.one_apply,hf.eq_iff,eq_comm]
    have c : ‖E‖ ≤ 1 := by
      have := l2_opNorm_conjTranspose_mul_self E
      rw [u,norm_one] at this
      nlinarith
    have e : A.submatrix f f=Eᴴ*A*E := by
      ext j k
      simp [E,Matrix.mul_apply]
    rw [e]
    refine (l2_opNorm_mul _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) c)
    refine (l2_opNorm_mul _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) h)
    rwa [l2_opNorm_conjTranspose]

/-- Arbitrary order, repeated labels, and odd or excessive degrees are included. -/
theorem insertion_bound (A : Matrix n n ℂ) (a : Aᵀ= -A) (h : ‖A‖ ≤ 1)
    {r : ℕ} (g : Fin r → n) :
    ‖berezinOn (gaussianOn A * insertion g)‖ ≤ 1 := by
  by_cases u : Function.Injective g
  · by_cases d : ∃ k, Fintype.card n = k*2+r
    · obtain ⟨k,hk⟩ := d
      obtain ⟨e,rfl⟩ := complete g u hk
      apply le_of_sq_le_sq _ zero_le_one
      rw [minor_square e A a,one_pow]
      exact determinant_le_one _ (coordinate_norm A _ (e.injective.comp Sum.inl_injective) h)
    · push Not at d
      rw [wrong_degree A g d,norm_zero]
      exact zero_le_one
  · rw [repeated_insertion g u,mul_zero,map_zero,norm_zero]
    exact zero_le_one

variable {N : ℕ+}
theorem massive_bound (cut : Lattice N) (U : GaugeField N) (h : Regular U) {m : ℝ}
    (hm : m^2 ≤ 1) {r : ℕ} (g : Fin r → Component N) :
    ‖berezin (gaussian (onSpin chargeConj*massive cut U m) * insertion g)‖ ≤ 1 := by
  apply insertion_bound
  · rw [transpose_mul,charge_transpose,mul_neg,massive_transpose cut U h]
  have u : star (onSpin (N:=N) chargeConj) * onSpin chargeConj=1 := by
    change ((onSpin (N:=N) chargeConj).map star)ᵀ * onSpin chargeConj=1
    rw [spin_conj,charge_conj,charge_transpose,neg_mul,field_square,neg_neg]
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change Paper.sq ((onSpin chargeConj*massive cut U m) *ᵥ x.ofLp) ≤ Paper.sq x.ofLp
  rw [← mulVec_mulVec,← form_square,u,form_one]
  simpa only [max_eq_right hm,one_mul] using (mass_bounds cut U h m x.ofLp).2.2

end
end Paper.Berezin
