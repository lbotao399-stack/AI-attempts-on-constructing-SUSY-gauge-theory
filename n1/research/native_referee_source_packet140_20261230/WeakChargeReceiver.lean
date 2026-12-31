import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The analytic receiver for the fixed-profile weak charge on word vectors.
The physical input supplies positive spectral densities and the exact local Ward identity.
This module implements the cross-density estimate, Haar scaling, and limiting receiver.
It does not construct any spectral measures or register lattice fields. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology
namespace WeakChargeReceiver

/-- Scalar positivity of the quadratic form on a phase-aligned cross coefficient. -/
theorem cross_square {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a*t^2 + 2*c*t + b) : c^2 ≤ a*b := by
  by_cases hz : a = 0
  · subst a
    suffices c = 0 by simp [this]
    by_contra hne
    have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
    have hh := h (-(b+1)/(2*c))
    have eqn : 2*c * (-(b+1)/(2*c)) = -(b+1) := by field_simp [hcp.ne']
    rw [zero_mul, zero_add, eqn] at hh
    linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    have hh := mul_nonneg ha (h (-c/a))
    have eqn : a * (a * (-c/a)^2 + 2*c*(-c/a) + b) = a*b-c^2 := by
      field_simp [hap.ne']; ring
    rw [eqn] at hh
    linarith

/-- Pointwise positive cross density is controlled by two diagonal densities. -/
theorem cross_density {a b c L K p g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hDiagA : a ≤ L) (hDiagB : b ≤ K*p^2*g^2)
    (hPSD : ∀ t : ℝ, 0 ≤ a*t^2 + 2*c*t + b) :
    c ≤ Real.sqrt (L*K)*p*g := by
  calc
    c ≤ Real.sqrt (a*b) := by
      rw [← Real.sqrt_sq hc]
      exact Real.sqrt_le_sqrt (cross_square ha hc hPSD)
    _ ≤ Real.sqrt (L*(K*p^2*g^2)) :=
      Real.sqrt_le_sqrt (mul_le_mul hDiagA hDiagB hb hL)
    _ = Real.sqrt (L*K)*p*g := by
      rw [show L*(K*p^2*g^2) = (L*K)*p^2*g^2 by ring,
        Real.sqrt_mul (mul_nonneg (mul_nonneg hL hK) (sq_nonneg p)),
        Real.sqrt_mul (mul_nonneg hL hK), Real.sqrt_sq hp, Real.sqrt_sq hg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [IsAddHaarMeasure μ]

/-- The linear momentum factor changes the spatial cutoff bound by exactly one power of R. -/
theorem momentum_scaling (φ : E → ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ p, ‖p‖ * R^(Module.finrank ℝ E) * φ (R • p) ∂μ) =
       R⁻¹ * ∫ k, ‖k‖ * φ k ∂μ := by
  have hpt (p : E) : ‖p‖ * R^(Module.finrank ℝ E) * φ (R • p) =
      (R^(Module.finrank ℝ E) / R) * (‖R • p‖ * φ (R • p)) := by
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    field_simp [hR.ne']
  simp_rw [hpt]
  rw [integral_const_mul, integral_comp_smul_of_nonneg μ (fun p => ‖p‖ * φ p) R (hR := hR.le)]
  simp only [smul_eq_mul]
  have hn : R^(Module.finrank ℝ E) ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp [hR.ne', hn]

/-- The cutoff charge pairing bound from the spectral density integral. -/
theorem pairing_bound (φ : E → ℝ) {R L : ℝ} (hR : 0 < R) (z : ℂ)
    (h : ‖z‖ ≤ L * (∫ p, ‖p‖ * R^(Module.finrank ℝ E) * φ (R • p) ∂μ)) :
    ‖z‖ ≤ (L * (∫ k, ‖k‖ * φ k ∂μ)) / R := by
  rw [momentum_scaling μ φ hR] at h
  convert h using 1; ring

/-- Integrate the pointwise cross-spectral estimate after the Gaussian multiplier
has been canceled and a compact momentum cutoff inserted. Integrability is supplied
by the physical source; the cutoff may be removed by a Schwartz limit separately. -/
theorem integral_cross_receiver (φ : E → ℝ) {R L : ℝ} (hR : 0 < R)
    (z : E → ℂ) (hz : Integrable z μ)
    (hM : Integrable (fun p => L * (‖p‖ * R^(Module.finrank ℝ E)*φ (R • p))) μ)
    (hdom : ∀ᵐ p ∂μ, ‖z p‖ ≤ L * (‖p‖ * R^(Module.finrank ℝ E)*φ (R • p))) :
    ‖∫ p, z p ∂μ‖ ≤ (L * (∫ k, ‖k‖ * φ k ∂μ)) / R := by
  apply pairing_bound μ φ hR
  calc
    ‖∫ p, z p ∂μ‖ ≤ ∫ p, ‖z p‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, L * (‖p‖ * R^(Module.finrank ℝ E)*φ (R • p)) ∂μ :=
      integral_mono_ae hz.norm hM hdom
    _ = _ := integral_const_mul _ _


/-- If physical errors and the vacuum pairing admit the given small bounds, the
localized current matrix element converges to the varied word matrix element. -/
theorem weak_limit {q w v e₁ e₂ : ℕ → ℂ} {target : ℂ} {C : ℝ}
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 target))
    (hv : ∀ n, ‖v n‖ ≤ C / ((n:ℝ)+1))
    (hword : ∀ n, q n = w n + v n + e₁ n + e₂ n) :
    Tendsto q atTop (𝓝 target) := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (((n:ℝ)+1)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hd
  have hbound : Tendsto (fun n : ℕ => C / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  have hv0 : Tendsto v atTop (𝓝 0) := squeeze_zero_norm (fun n => hv n) hbound
  have hsum := ((hw.add hv0).add he₁).add he₂
  simpa only [add_zero, ← hword] using hsum

/-- The compact truncation proof only needs a positive decay power, not the sharper inverse-linear rate. -/
theorem weak_limit_power {q w v e₁ e₂ : ℕ → ℂ} {target : ℂ} {C δ : ℝ}
    (hδ : 0 < δ)
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 target))
    (hv : ∀ n, ‖v n‖ ≤ C * ((n:ℝ)+1)^(-δ))
    (hword : ∀ n, q n = w n + v n + e₁ n + e₂ n) :
    Tendsto q atTop (𝓝 target) := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp hd
  have hbound : Tendsto (fun n : ℕ => C * ((n:ℝ)+1)^(-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have hv0 : Tendsto v atTop (𝓝 0) := squeeze_zero_norm (fun n => hv n) hbound
  have hsum := ((hw.add hv0).add he₁).add he₂
  simpa only [add_zero, ← hword] using hsum


end WeakChargeReceiver
#print axioms WeakChargeReceiver.cross_square
#print axioms WeakChargeReceiver.cross_density
#print axioms WeakChargeReceiver.momentum_scaling
#print axioms WeakChargeReceiver.pairing_bound
#print axioms WeakChargeReceiver.weak_limit

#print axioms WeakChargeReceiver.integral_cross_receiver
#print axioms WeakChargeReceiver.weak_limit_power
