import SigmaCoefficients
import Paper.Bilinear

/-! # The discrete axial identity on the full mass polynomial -/
namespace Paper.Occupied
open Polynomial Matrix MeasureTheory
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

theorem quarter_charge :
    subst (diagonal quarter) (form (onSpin (N:=N) chargeConj)) = -form (onSpin chargeConj) := by
  have he : (diagonal quarter)ᵀ * onSpin (N:=N) chargeConj * diagonal quarter =
      -onSpin chargeConj := by
    ext ⟨x,i,a⟩ ⟨y,j,b⟩
    simp only [diagonal_transpose,diagonal_mul,mul_diagonal,Matrix.neg_apply]
    by_cases h : x = y
    · subst y
      by_cases g : a = b
      · subst b
        fin_cases i <;> fin_cases j <;>
          simp [onSpin,quarter,chirality,chargeConj,Matrix.one_apply]
      · simp [onSpin,Matrix.one_apply,g]
    · simp [onSpin,h]
  rw [subst_form,he,← neg_one_smul ℂ (onSpin (N:=N) chargeConj),chargeForm_smul,neg_one_smul]

theorem sigma_odd (U : GaugeField N) (hu : Regular U) {k : ℤ}
    (hk : latticeIndex cut U = 4*k) {j : ℕ} (hj : Odd j) :
    fiber cut U (form (onSpin chargeConj)^j) = 0 := by
  have h := fiber_rotation cut U hu (Real.pi/2) (form (onSpin chargeConj)^j)
  rw [site_quarter,hk,show Complex.exp (Complex.I*((Real.pi/2:ℝ):ℂ)*(4*k))=1 by
    rw [show Complex.I*((Real.pi/2:ℝ):ℂ)*(4*k)=k*(2*Real.pi*Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k,map_pow,quarter_charge,hj.neg_pow,map_neg,one_mul] at h
  linear_combination (-1/2:ℂ)*h

theorem massPoly_odd (U : GaugeField N) (hu : Regular U) {k : ℤ}
    (hk : latticeIndex cut U = 4*k) {j : ℕ} (hj : Odd j) :
    (massPoly cut U).coeff j = 0 := by
  by_cases h : j ≤ 6*N.val^4
  · have he := sigma_coeff cut U hu j h
    rw [sigma_odd cut U hu hk hj] at he
    have hn : (j.factorial:ℂ) * sigmaConstant N ≠ 0 := mul_ne_zero
      (by exact_mod_cast Nat.factorial_ne_zero j) sigmaConstant_ne
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hn)
  exact coeff_eq_zero_of_natDegree_lt ((mass_degree cut U hu (massPoly_eval cut U)).trans_lt
    (lt_of_not_ge h))

variable {μ : Measure (GaugeField (N*2))}
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U) ∧ ∃ k : ℤ,
      latticeIndex cut (fermionLinks U) = 4*k)
include h in
theorem massCoeff_odd {j : ℕ} (hj : Odd j) : massCoeff cut μ j = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with U hu
  obtain ⟨hr,k,hk⟩ := hu
  exact massPoly_odd cut _ hr hk hj

include h in
theorem massVacuum_odd {j : ℕ} (hj : Odd j) : (massVacuum cut μ).coeff j = 0 := by
  rw [massVacuum,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow]
  split_ifs with hi
  · subst i
    exact massCoeff_odd cut h hj
  · rfl

end
end Paper.Occupied
