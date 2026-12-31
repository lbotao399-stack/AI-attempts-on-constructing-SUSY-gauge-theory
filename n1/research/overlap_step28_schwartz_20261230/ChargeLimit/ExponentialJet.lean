import ChargeLimit.UniformMultiplier

/-! Derivatives of a complex exponential of a real-linear functional.
This uses the same differentiation through the scalar-action map as
SchwartzKernel.Wave, retaining the nonconstant exponential modulus. -/
noncomputable section
open Real SchwartzKernel
open scoped ContDiff
namespace ChargeLimit.Tubes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma exponential_jet (L : V →L[ℝ] ℂ) (x : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun ξ => Complex.exp (L ξ)) x‖ ≤ ‖L‖^n * exp (L x).re := by
  induction n with
  | zero => simp [Complex.norm_exp]
  | succ n ih =>
    let M : ℂ →L[ℝ] V →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip L
    have hM : ‖M‖ ≤ ‖L‖ := M.opNorm_le_bound (norm_nonneg _) fun z => by
      change ‖z • L‖ ≤ _
      rw [norm_smul,mul_comm]
    have e : fderiv ℝ (fun x => Complex.exp (L x)) = M ∘ (fun x => Complex.exp (L x)) :=
      funext fun x => (L.hasFDerivAt (x:=x)).cexp.fderiv
    have hc : ContDiff ℝ ∞ (fun ξ => Complex.exp (L ξ)) := L.contDiff.cexp
    rw [← norm_iteratedFDeriv_fderiv,e,M.iteratedFDeriv_comp_left hc.contDiffAt
      (by exact_mod_cast le_top),pow_succ',mul_assoc]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul hM ih (norm_nonneg _) (norm_nonneg _))

lemma polynomial_decay {c r B u : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hu : u ≤ B - c*r) (n : ℕ) :
    (1+r)^n * exp u ≤ (n.factorial:ℝ) * exp (B+c) / c^n := by
  have hp : 0 < (n.factorial:ℝ) := by positivity
  have h := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp (c*(1+r))
    (show 0 ≤ c*(1+r) by positivity) n)
  rw [le_div_iff₀ (pow_pos hc _)]
  calc
    _ = (c*(1+r))^n * exp u := by rw [mul_pow]; ring
    _ ≤ exp (c*(1+r)) * n.factorial * exp u :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = n.factorial * exp (c*(1+r)+u) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le

lemma jet_zero_off {g : V → ℂ} {x : V} (hx : x ∉ tsupport g) (n : ℕ) :
    iteratedFDeriv ℝ n g x = 0 := by
  have hz : g =ᶠ[nhds x] (0 : V → ℂ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
  simp

lemma exponential_product (g : V → ℂ) (hg : ContDiff ℝ ∞ g) {p n : ℕ} {C R : ℝ}
    (hb : JetBound g n p C) (x : V) (L : V →L[ℝ] ℂ)
    (hr : 1 ≤ R) (hl : ‖L‖ ≤ R) :
    ‖iteratedFDeriv ℝ n (fun ξ => g ξ * Complex.exp (L ξ)) x‖ ≤
      (2^n * C * R^n) * (1+‖x‖)^p * exp (L x).re := by
  have h (j) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (fun ξ => Complex.exp (L ξ)) x‖ ≤
      R^n * exp (L x).re :=
    (exponential_jet L x j).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) hl j).trans (pow_le_pow_right₀ hr hj)) (exp_pos _).le)
  refine (product_bound hg L.contDiff.cexp x (fun i hi => hb i hi x) h).trans_eq ?_
  ring

end ChargeLimit.Tubes
