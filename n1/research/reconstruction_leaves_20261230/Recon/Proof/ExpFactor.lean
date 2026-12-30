import Recon.Stmt.Tube

/-! # Proof of the node `ExpFactor`

On the closed support of `B` the exponential decays like `e^{-c‖p‖}`, off it all derivatives vanish. Half of the decay pays for `g`, the
other half for the polynomials. -/

noncomputable section

open scoped ContDiff Topology
open Filter Complex

namespace Recon.ExpFactorProof

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Leibniz rule with one bound for each factor. -/
theorem product_bound {p q : V → ℂ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : V) {n : ℕ} {P Q : ℝ}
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

theorem contDiff_expl (l : V →L[ℝ] ℂ) : ContDiff ℝ ∞ fun p => cexp (l p) := l.contDiff.cexp

/-- The derivatives of `e^l`. -/
theorem norm_iteratedFDeriv_expl (l : V →L[ℝ] ℂ) (x : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p => cexp (l p)) x‖ ≤ ‖l‖ ^ n * Real.exp (l x).re := by
  induction n with
  | zero => simp [Complex.norm_exp]
  | succ n ih =>
    let M : ℂ →L[ℝ] V →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip l
    have hM : ‖M‖ ≤ ‖l‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖z * l v‖ ≤ _
      calc _ = ‖z‖ * ‖l v‖ := norm_mul _ _
        _ ≤ ‖z‖ * (‖l‖ * ‖v‖) := mul_le_mul_of_nonneg_left (l.le_opNorm v) (norm_nonneg _)
        _ = _ := by ring
    have e : fderiv ℝ (fun p => cexp (l p)) = M ∘ fun p => cexp (l p) := by
      ext1 y; exact (l.hasFDerivAt (x := y)).cexp.fderiv
    rw [← norm_iteratedFDeriv_fderiv, e, M.iteratedFDeriv_comp_left (contDiff_expl l).contDiffAt (by exact_mod_cast le_top), pow_succ',
      mul_assoc]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul hM ih (norm_nonneg _) (norm_nonneg _))

/-- A polynomial times a decaying exponential is bounded. -/
theorem poly_exp {r : ℝ} (hr : 0 < r) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ m * Real.exp (-(r * t)) ≤ m.factorial / r ^ m * Real.exp r := by
  have h := Real.pow_div_factorial_le_exp (r * (1 + t)) (by positivity) m
  have h0 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ h0, mul_pow] at h
  have h1 : (1 + t) ^ m ≤ m.factorial / r ^ m * Real.exp (r * (1 + t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ m.factorial / r ^ m * Real.exp (r * (1 + t)) * Real.exp (-(r * t)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The decay holds on the closed support. -/
theorem decay_tsupport {B : V → ℂ} {l : V →L[ℝ] ℂ} {c C : ℝ} (h : ∀ p, B p ≠ 0 → c * ‖p‖ ≤ C - (l p).re) :
    ∀ p ∈ tsupport B, c * ‖p‖ ≤ C - (l p).re :=
  closure_minimal h (isClosed_le (by fun_prop) (continuous_const.sub (continuous_re.comp l.continuous)))

/-- The node `ExpFactor`. Finite dimension is not used. -/
theorem _root_.Recon.expFactor : ExpFactor := by
  intro V _ _ _ B hB l ⟨c, hc, C, hl⟩
  refine ⟨c / 2, by positivity, fun a k n => ?_⟩
  obtain ⟨b, D, D0, hD⟩ := hB.norm_iteratedFDeriv_le_uniform_aux n
  let S : ℝ := (k + b + a).factorial / (c / 2) ^ (k + b + a) * Real.exp (c / 2)
  let A : ℝ := 2 ^ n * (2 ^ n * D * (1 + ‖l‖) ^ n * Real.exp C)
  have A0 : 0 ≤ A := by positivity
  refine ⟨A * S, fun g K hg hK p => ?_⟩
  have K0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have cBg : ContDiff ℝ ∞ fun p => B p * g p := hB.1.mul hg
  by_cases hp : p ∈ tsupport B
  swap
  · have h0 : iteratedFDeriv ℝ n (fun p => B p * g p * cexp (l p)) p = 0 := by
      by_contra hne
      refine hp (closure_mono (fun q hq => ?_) (support_iteratedFDeriv_subset (𝕜 := ℝ) n hne))
      exact fun h => hq (by simp [h])
    rw [h0, norm_zero, mul_zero]; positivity
  set t := ‖p‖
  have t0 : 0 ≤ t := norm_nonneg p
  have h1 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p => B p * g p) p‖ ≤ 2 ^ n * (D * (1 + t) ^ b * (K * (1 + t) ^ a * Real.exp (c / 2 * t))) :=
    fun i hi => (product_bound hB.1 hg p (fun j hj => hD j (hj.trans hi) p) fun j hj => hK j (hj.trans hi) p).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (by positivity))
  have h2 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p => cexp (l p)) p‖ ≤ (1 + ‖l‖) ^ n * Real.exp (C - c * t) := fun i hi =>
    (norm_iteratedFDeriv_expl l p i).trans (mul_le_mul
      ((pow_le_pow_left₀ (norm_nonneg l) (by linarith) i).trans (pow_le_pow_right₀ (by linarith [norm_nonneg l]) hi))
      (Real.exp_le_exp.mpr (by linarith [decay_tsupport hl p hp])) (Real.exp_pos _).le (by positivity))
  have e : Real.exp (c / 2 * t) * Real.exp (C - c * t) = Real.exp C * Real.exp (-(c / 2 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ ≤ (1 + t) ^ k * (2 ^ n * (2 ^ n * (D * (1 + t) ^ b * (K * (1 + t) ^ a * Real.exp (c / 2 * t))) *
        ((1 + ‖l‖) ^ n * Real.exp (C - c * t)))) :=
        mul_le_mul (pow_le_pow_left₀ t0 (by linarith) k) (product_bound cBg (contDiff_expl l) p h1 h2) (norm_nonneg _) (by positivity)
    _ = 2 ^ n * (2 ^ n * D * (1 + ‖l‖) ^ n) * K * (1 + t) ^ (k + b + a) * (Real.exp (c / 2 * t) * Real.exp (C - c * t)) := by
        rw [pow_add, pow_add]; ring
    _ = A * K * ((1 + t) ^ (k + b + a) * Real.exp (-(c / 2 * t))) := by rw [e]; simp only [A]; ring
    _ ≤ A * K * S := mul_le_mul_of_nonneg_left (poly_exp (by positivity) _ t0) (by positivity)
    _ = A * S * K := by ring

example : ExpFactor := expFactor

end Recon.ExpFactorProof
