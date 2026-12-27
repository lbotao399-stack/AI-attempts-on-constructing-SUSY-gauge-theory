import XuGap.LiftContinuation

/-!
# The positive-energy phase and the residual unit-band generator
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem lift_exp_bound (A : X →L[ℂ] X) : ‖NormedSpace.exp ℂ A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ]
  apply (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).norm_le_of_bounded
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖)
  intro n
  rw [norm_smul (n.factorial:ℂ)⁻¹ (A^n),norm_inv,Complex.norm_natCast,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

def inTransferBand (A : X →L[ℂ] X) (j : ℕ) : Prop :=
  ‖A - (j * Complex.I) • (1 : X →L[ℂ] X)‖ ≤ 1

omit [CompleteSpace X] in
theorem inTransferBand.norm {A : X →L[ℂ] X} {j : ℕ} (ha : inTransferBand A j) :
    ‖A‖ ≤ 1 + j := by
  have h : ‖(j * Complex.I) • (1 : X →L[ℂ] X)‖ ≤ (j:ℝ) := by
    rw [norm_smul (j * Complex.I) (1 : X →L[ℂ] X),norm_mul,Complex.norm_I,mul_one,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  unfold inTransferBand at ha
  linarith [norm_sub_norm_le A ((j * Complex.I) • (1 : X →L[ℂ] X))]

theorem inTransferBand.bound {A : X →L[ℂ] X} {j : ℕ} (ha : inTransferBand A j)
    (z : ℂ) (hz : z ∈ upperTime) : ‖NormedSpace.exp ℂ (z • A)‖ ≤ Real.exp ‖z‖ := by
  let B := A - (j * Complex.I) • (1 : X →L[ℂ] X)
  let u := z * (j * Complex.I)
  have e : z • A = algebraMap ℂ (X →L[ℂ] X) u + z • B := by
    rw [Algebra.algebraMap_eq_smul_one]
    unfold u B
    rw [← smul_smul,smul_sub]
    abel
  have he : ‖Complex.exp u‖ ≤ 1 := by
    have h : 0 ≤ z.im := hz
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp [u, mul_nonneg h (Nat.cast_nonneg (α := ℝ) j)]
  rw [e,NormedSpace.exp_add_of_commute (Algebra.commutes u (z • B)),
    ← NormedSpace.algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,← Complex.exp_eq_exp_ℂ,norm_smul (Complex.exp u) (NormedSpace.exp ℂ (z • B))]
  refine (mul_le_of_le_one_left (norm_nonneg _) he).trans ((lift_exp_bound _).trans ?_)
  rw [Real.exp_le_exp,norm_smul z B]
  exact mul_le_of_le_one_right (norm_nonneg _) ha

theorem lift_exp_eq (A : X →L[ℂ] X) (U : ℝ → X)
    (hd : ∀ t, HasDerivAt U (A (U t)) t) (s t : ℝ) :
    NormedSpace.exp ℂ ((t:ℂ) • A) (U s) = U (s + t) := by
  let F (u : ℝ) := NormedSpace.exp ℂ (((t-u:ℝ):ℂ) • A) (U (s+u))
  have h (u : ℝ) : HasDerivAt F 0 u := by
    have h₁ := (hasDerivAt_exp_smul_const A (((t-u:ℝ):ℂ))).scomp (h := fun v => ((t-v:ℝ):ℂ)) u
      (((hasDerivAt_id' u).const_sub t).ofReal_comp)
    have h₂ := (hd (s+u)).scomp (h := fun v => s + v) u ((hasDerivAt_id' u).const_add s)
    have h₃ := (ContinuousLinearMap.restrictScalarsL ℂ X X ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h₁
    simpa only [F, Function.comp_def, ContinuousLinearMap.coe_restrict_scalarsL',
      ContinuousLinearMap.coe_restrictScalars', Complex.ofReal_neg,Complex.ofReal_one,
      neg_smul,one_smul,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
      neg_add_cancel] using h₃.clm_apply h₂
  have h₀ := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) 0 t
  simpa [F,NormedSpace.exp_zero] using h₀

#print axioms XuGap.lift_exp_bound
#print axioms XuGap.inTransferBand.norm
#print axioms XuGap.inTransferBand.bound
#print axioms XuGap.lift_exp_eq

end XuGap
