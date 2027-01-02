import PowerTrace.Calculus

/-! Compute with a real list in a single unitary eigenbasis. The determinant and trace will not depend on the basis choice. -/
namespace XuGap.PowerTrace
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ)
variable (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℝ)
local notation "E" => Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U

def along := E (Matrix.diagonal (fun i => (d i:ℂ)))

theorem one : along U (fun _ => 1) = 1 := by
  simp [along]

theorem add (f : ι → ℝ) : along U d + along U f = along U (fun i => d i+f i) := by
  simp only [along,← map_add,diagonal_add,Complex.ofReal_add]

theorem sub (f : ι → ℝ) : along U d - along U f = along U (fun i => d i-f i) := by
  simp only [along,← map_sub,diagonal_sub,Complex.ofReal_sub]

theorem mul (f : ι → ℝ) : along U d * along U f = along U (fun i => d i*f i) := by
  simp only [along,← map_mul,diagonal_mul_diagonal,Complex.ofReal_mul]

theorem pow (j : ℕ) : (along U d)^j = along U (fun i => (d i)^j) := by
  simp only [along,← map_pow,diagonal_pow,Complex.ofReal_pow]
  rfl

theorem quarter :
    (1/4:ℂ) • along U d = along U (fun i => d i/4) := by
  unfold along
  rw [← map_smul,← diagonal_smul]
  congr 2
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem step_spectral (j : ℕ) :
    correction (along U d) j = along U (fun i => factor (d i) j) := by
  induction j with
  | zero => exact (one U).symm
  | succ j ih =>
    rw [correction,ih,pow,← one U,sub,mul,sub,quarter,add,mul]
    rfl

theorem residual_spectral (j : ℕ) :
    residual (along U d) j = along U (fun i => loss (d i) j) := by
  rw [residual,step_spectral,pow,← one U,sub,mul,sub]
  rfl

end

/-! Conjugation leaves determinant and trace unchanged. The norm estimate uses the Euclidean operator norm. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ)
variable (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℝ)
local notation "E" => Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U

theorem det_along : (along U d).det = ((∏ i, d i : ℝ) : ℂ) := by
  let V := U.val
  change (V * diagonal (fun i => (d i:ℂ)) * star V).det = _
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ (star V).det,← mul_assoc,← Matrix.det_mul,
    show star V * V = 1 from U.property.1,Matrix.det_one,one_mul,Matrix.det_diagonal,
    Complex.ofReal_prod]

theorem trace_along : (Matrix.trace (along U d)).re = ∑ i, d i := by
  let V := U.val
  change (Matrix.trace (V * diagonal (fun i => (d i:ℂ)) * star V)).re = _
  rw [Matrix.trace_mul_comm,← mul_assoc,show star V * V = 1 from U.property.1,one_mul]
  simp [Matrix.trace, Matrix.diag]

theorem norm_along [Nonempty ι] {r : ℝ} (hr : 0 ≤ r) (hd : ∀ i, |d i| ≤ r) :
    ‖along U d‖ ≤ r := by
  let V := U.val
  have a := ActualU1MatrixSpectralU01.unitary_norm V U.property.1
  have b := ActualU1MatrixSpectralU01.diagonal_norm_le (fun i => (d i:ℂ)) r hr
    (fun i => by simpa [Complex.norm_real,Real.norm_eq_abs] using hd i)
  change ‖V * diagonal (fun i => (d i:ℂ)) * star V‖ ≤ _
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star,a,mul_one]
  exact (norm_mul_le _ _).trans (by rw [a,one_mul]; exact b)

end

/-! Powers of the original squared defect bound the corrected trace. All inequalities include eigenvalues of modulus one. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ)
variable [Nonempty ι] (hX : X.IsHermitian) (hx : ‖X‖ ≤ 1) (j : ℕ)

omit [Nonempty ι] in
include hX in
theorem diagonalize :
    X^2 = along hX.eigenvectorUnitary (fun i => (hX.eigenvalues i)^2) := by
  rw [← pow]
  exact congrArg (fun M => M^2) hX.spectral_theorem

include hx in
theorem interval (i : ι) : (hX.eigenvalues i)^2 ∈ Set.Icc (0:ℝ) 1 := by
  have a := (ActualU1PolarityConvergenceU01.eigen_abs_le_norm _ hX i).trans hx
  exact ⟨sq_nonneg _,by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) a⟩

include hX hx

theorem det_bounds :
    (correction (X^2) j).det = ((correction (X^2) j).det.re:ℂ) ∧
    1 ≤ (correction (X^2) j).det.re := by
  rw [diagonalize X hX,step_spectral,det_along,Complex.ofReal_re]
  exact ⟨rfl,Finset.one_le_prod (fun i _ => (growth (interval X hX hx i) j).1)⟩

theorem norm_bound : ‖correction (X^2) j‖ ≤ (5/4:ℝ)^j := by
  rw [diagonalize X hX,step_spectral]
  refine norm_along _ _ (by positivity) ?_
  intro i
  have a := growth (interval X hX hx i) j
  rw [abs_of_nonneg (zero_le_one.trans a.1)]
  exact a.2

theorem contraction : ‖1-residual (X^2) j‖ ≤ 1 := by
  rw [diagonalize X hX,residual_spectral,← one hX.eigenvectorUnitary,sub]
  refine norm_along _ _ zero_le_one ?_
  intro i
  have a := unit (interval X hX hx i) j
  rw [abs_of_nonneg (sub_nonneg.mpr a.2)]
  exact sub_le_self _ a.1

theorem trace_bound :
    (Matrix.trace (residual (X^2) j)).re ≤ (Matrix.trace ((X^2)^(2^j:ℕ))).re := by
  rw [diagonalize X hX,residual_spectral,pow,trace_along,trace_along]
  exact Finset.sum_le_sum (fun i _ => (power (interval X hX hx i) j).2)

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.along
#print axioms XuGap.PowerTrace.one
#print axioms XuGap.PowerTrace.add
#print axioms XuGap.PowerTrace.sub
#print axioms XuGap.PowerTrace.mul
#print axioms XuGap.PowerTrace.pow
#print axioms XuGap.PowerTrace.quarter
#print axioms XuGap.PowerTrace.step_spectral
#print axioms XuGap.PowerTrace.residual_spectral
#print axioms XuGap.PowerTrace.det_along
#print axioms XuGap.PowerTrace.trace_along
#print axioms XuGap.PowerTrace.norm_along
#print axioms XuGap.PowerTrace.diagonalize
#print axioms XuGap.PowerTrace.interval
#print axioms XuGap.PowerTrace.det_bounds
#print axioms XuGap.PowerTrace.norm_bound
#print axioms XuGap.PowerTrace.contraction
#print axioms XuGap.PowerTrace.trace_bound
