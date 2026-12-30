import SchwartzKernel.Basic

/-! # Plane waves and the Leibniz bound -/

noncomputable section

open scoped ContDiff SchwartzMap Topology FourierTransform InnerProductSpace Real
open MeasureTheory Filter Complex

namespace SchwartzKernel

section Products
variable {V : Type*} [NormedAddCommGroup V]

theorem product_bound [NormedSpace ℝ V] {p q : V → ℂ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : V) {n : ℕ} {P Q : ℝ}
    (h1 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i p x‖ ≤ P) (h2 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i q x‖ ≤ Q) :
    ‖iteratedFDeriv ℝ n (fun x => p x * q x) x‖ ≤ 2 ^ n * (P * Q) := by
  refine (norm_iteratedFDeriv_mul_le (N := (∞ : WithTop ℕ∞)) hp hq x (by exact_mod_cast le_top)).trans ?_
  have P0 : 0 ≤ P := (norm_nonneg _).trans (h1 0 (Nat.zero_le _))
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (P * Q) := Finset.sum_le_sum fun i hi => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (h1 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (h2 _ (Nat.sub_le _ _))
          (norm_nonneg _) P0) (Nat.cast_nonneg _)
    _ = 2 ^ n * (P * Q) := by
        rw [← Finset.sum_mul]; congr 1
        exact_mod_cast Nat.sum_range_choose n

theorem one_add_split (x y : V) : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
  have := norm_le_norm_add_norm_sub' x y
  nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x - y))]

theorem one_add_split' (x y : V) : 1 + ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖x - y‖) := by
  have := norm_le_norm_add_norm_sub x y
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg (x - y))]
end Products

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The plane wave `e^{2πi⟨x,ξ⟩}`. -/
def wave (ξ x : V) : ℂ := cexp (((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * I)

theorem norm_wave (ξ x : V) : ‖wave ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem contDiff_wave_uncurried : ContDiff ℝ ∞ fun z : V × V => wave z.1 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : V × V => ⟪z.2, z.1⟫_ℝ := contDiff_snd.inner ℝ contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : V × V => 2 * π * ⟪z.2, z.1⟫_ℝ := contDiff_const.mul h1
  have h3 : ContDiff ℝ ∞ fun z : V × V => ((2 * π * ⟪z.2, z.1⟫_ℝ : ℝ) : ℂ) := ofRealCLM.contDiff.comp h2
  exact (h3.mul contDiff_const).cexp

theorem contDiff_wave (ξ : V) : ContDiff ℝ ∞ (wave ξ) := by
  have h1 : ContDiff ℝ ∞ fun x : V => ⟪x, ξ⟫_ℝ := contDiff_id.inner ℝ contDiff_const
  have h2 : ContDiff ℝ ∞ fun x : V => 2 * π * ⟪x, ξ⟫_ℝ := contDiff_const.mul h1
  have h3 : ContDiff ℝ ∞ fun x : V => ((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) := ofRealCLM.contDiff.comp h2
  exact (h3.mul contDiff_const).cexp

/-- The logarithmic derivative of the plane wave. -/
def dwave (ξ : V) : V →L[ℝ] ℂ := (2 * π * I : ℂ) • ofRealCLM.comp (innerSL ℝ ξ)

theorem fderiv_wave (ξ : V) : fderiv ℝ (wave ξ) = fun x => wave ξ x • dwave ξ := by
  ext1 x
  have h : HasFDerivAt (fun x : V => ((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * I) (dwave ξ) x := by
    have e : (fun x : V => ((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * I) = dwave ξ := by
      ext x; simp [dwave, real_inner_comm]; ring
    rw [e]; exact (dwave ξ).hasFDerivAt
  exact h.cexp.fderiv

theorem norm_dwave (ξ : V) : ‖dwave ξ‖ ≤ 2 * π * ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have := abs_real_inner_le_norm ξ x
  simp only [dwave, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply, ofRealCLM_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  nlinarith [Real.pi_pos]

theorem norm_iteratedFDeriv_wave (ξ x : V) (n : ℕ) : ‖iteratedFDeriv ℝ n (wave ξ) x‖ ≤ (2 * π * ‖ξ‖) ^ n := by
  induction n with
  | zero => simp [norm_wave]
  | succ n ih =>
    let M : ℂ →L[ℝ] V →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip (dwave ξ)
    have hM : ‖M‖ ≤ 2 * π * ‖ξ‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖z * dwave ξ v‖ ≤ _
      have h := ((dwave ξ).le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_dwave ξ) (norm_nonneg v))
      calc _ = ‖z‖ * ‖dwave ξ v‖ := norm_mul _ _
        _ ≤ ‖z‖ * (2 * π * ‖ξ‖ * ‖v‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = _ := by ring
    have e : fderiv ℝ (wave ξ) = M ∘ wave ξ := fderiv_wave ξ
    rw [← norm_iteratedFDeriv_fderiv, e, M.iteratedFDeriv_comp_left (contDiff_wave ξ).contDiffAt (by exact_mod_cast le_top), pow_succ']
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul hM ih (norm_nonneg _) (by positivity))

theorem norm_wave_le {ξ x : V} {n m : ℕ} (h : n ≤ m) : ‖iteratedFDeriv ℝ n (wave ξ) x‖ ≤ (2 * π) ^ m * (1 + ‖ξ‖) ^ m := by
  rw [← mul_pow]
  have h1 : (1 : ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
  have h2 : 2 * π * ‖ξ‖ ≤ 2 * π * (1 + ‖ξ‖) := by nlinarith
  have h3 : 1 ≤ 2 * π * (1 + ‖ξ‖) := by nlinarith [mul_nonneg (zero_le_one.trans h1) (norm_nonneg ξ)]
  exact (norm_iteratedFDeriv_wave ξ x n).trans ((pow_le_pow_left₀ (by positivity) h2 n).trans (pow_le_pow_right₀ h3 h))

end SchwartzKernel
