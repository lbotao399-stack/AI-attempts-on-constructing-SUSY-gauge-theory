-- SPDX-License-Identifier: Apache-2.0
import OctoberOutputComparison

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory

/-- Comparing unnormalized second moments also requires comparing the output vacua. -/
theorem ward_residual_weight_comparison {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (V W F : X → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hv : ∀ x, 0 ≤ V x)
    (hvw : ∀ x, V x ≤ K * W x) (hwv : ∀ x, W x ≤ K * V x)
    (iV : Integrable V μ) (iW : Integrable W μ)
    (iFV : Integrable (fun x => F x ^ 2 * V x) μ)
    (iFW : Integrable (fun x => F x ^ 2 * W x) μ) :
    (∫ x, F x ^ 2 * W x ∂μ) * (∫ x, V x ∂μ) ≤
      K ^ 2 * ((∫ x, F x ^ 2 * V x ∂μ) * (∫ x, W x ∂μ)) := by
  have h1 : (∫ x, F x ^ 2 * W x ∂μ) ≤ K * (∫ x, F x ^ 2 * V x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono iFW (iFV.const_mul K)
    intro x
    calc
      _ ≤ F x ^ 2 * (K * V x) := mul_le_mul_of_nonneg_left (hwv x) (sq_nonneg _)
      _ = _ := by ring
  have h2 : (∫ x, V x ∂μ) ≤ K * (∫ x, W x ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono iV (iW.const_mul K) hvw
  have h := mul_le_mul h1 h2 (integral_nonneg hv)
    (mul_nonneg hk (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hv x))))
  linarith only [h]

/-- Both independent October histories contribute to the observed likelihood.
The residual may include any fixed intercept before each change of output. -/
theorem october_pair_ward_variance {c f : Side} (S : StepData c f) {G : Gauge}
    (β : ℝ) (V W : Fin 2 → Config G c) (d : Edge (Site c) → ℝ)
    (hVW : ∀ i e (q : G.El), -β * S.kernel.penalty * G.price (V i e * q⁻¹) ≤
      d e + -β * S.kernel.penalty * G.price (W i e * q⁻¹))
    (hWV : ∀ i e (q : G.El), -β * S.kernel.penalty * G.price (W i e * q⁻¹) ≤
      d e + -β * S.kernel.penalty * G.price (V i e * q⁻¹))
    (μ : Measure (Config G f × Config G f)) (F : Config G f × Config G f → ℝ)
    (L : (Fin 2 → Config G c) → Config G f × Config G f → ℝ)
    (hL : ∀ O x, L O x = S.density β x.1 (O 0) * S.density β x.2 (O 1))
    (iV : Integrable (L V) μ) (iW : Integrable (L W) μ)
    (iFV : Integrable (fun x => F x ^ 2 * L V x) μ)
    (iFW : Integrable (fun x => F x ^ 2 * L W x) μ) :
    (∫ x, F x ^ 2 * L W x ∂μ) * (∫ x, L V x ∂μ) ≤
      (Real.exp (∑ e, d e)) ^ 4 * ((∫ x, F x ^ 2 * L V x ∂μ) * (∫ x, L W x ∂μ)) := by
  let k := Real.exp (∑ e, d e)
  have hk : 0 ≤ k := (Real.exp_pos _).le
  have pos (O : Fin 2 → Config G c) (x : Config G f × Config G f) : 0 ≤ L O x := by
    rw [hL]
    exact mul_nonneg (recovered_density_positive S β _ _) (recovered_density_positive S β _ _)
  have comp (A B : Fin 2 → Config G c) (x : Config G f × Config G f)
      (hb : ∀ i e (q : G.El), -β * S.kernel.penalty * G.price (A i e * q⁻¹) ≤
        d e + -β * S.kernel.penalty * G.price (B i e * q⁻¹)) : L A x ≤ k ^ 2 * L B x := by
    rw [hL, hL]
    have h := mul_le_mul (density_output_le S β x.1 (A 0) (B 0) d (hb 0))
      (density_output_le S β x.2 (A 1) (B 1) d (hb 1)) (recovered_density_positive S β _ _)
      (mul_nonneg hk (recovered_density_positive S β _ _))
    dsimp [k] at *
    linarith only [h]
  have h := ward_residual_weight_comparison μ (L V) (L W) F (k ^ 2) (sq_nonneg _)
    (pos V) (fun x => comp V W x hVW) (fun x => comp W V x hWV) iV iW iFV iFW
  convert h using 1
  dsimp [k]
  ring

#print axioms october_pair_ward_variance
end OctoberRecovery
