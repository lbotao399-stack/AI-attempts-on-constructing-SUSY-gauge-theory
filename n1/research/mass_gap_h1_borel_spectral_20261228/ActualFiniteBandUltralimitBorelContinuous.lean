import XuGap.ActualFiniteBandUltralimitBorelRead
import XuGap.ActualFiniteBandUltralimitMeasureNormalize

/-! Actual Borel calculus agrees with the componentwise auxiliary read for
bounded continuous symbols. In particular translations are the original
rescaled translation group, and the constant-one read is the identity. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem ballPlateau_read_strong (x : Hilbert U S e he) (hp : ∀ n, 0 < e n) :
    Tendsto (fun n : ℕ => ccRead U S e he (ballPlateau (n:ℝ)) x) atTop (𝓝 x) := by
  let A (n : ℕ) := ccRead U S e he (ballPlateau (n:ℝ))
  let P (n : ℕ) := scaledCut U S e he (n:ℝ) (by positivity)
  have hA : ∀ n v, ‖A n v‖ ≤ ‖v‖ := by
    intro n v
    have hk (p : FourMomentum) : ‖ccSymbol (ballPlateau (n:ℝ)) p‖ ≤ 1 := by
      rw [ccSymbol,Complex.norm_real,Real.norm_of_nonneg (ballPlateau_bounds _ _).1]
      exact (ballPlateau_bounds _ _).2
    unfold A ccRead
    rw [readBounded_eq U S e he _ _ 1 hk]
    simpa using auxRead_bound U S e he _ _ 1 hk v
  have hAP (n : ℕ) : A n (P n x) = P n x :=
    DFunLike.congr_fun (ballPlateau_read_cut U S e he (n:ℝ) (by positivity) hp) x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hPn : Tendsto (fun n => P n x) atTop (𝓝 x) := scaledCut_exhaust U S e he x
  have hd := (tendsto_iff_norm_sub_tendsto_zero.mp hPn).const_mul 2
  simp only [mul_zero] at hd
  apply squeeze_zero (fun n => norm_nonneg _) _ hd
  intro n
  change ‖A n x-x‖ ≤ _
  calc
    ‖A n x-x‖ = ‖A n (x-P n x)+(P n x-x)‖ := by rw [map_sub,hAP]; abel_nf
    _ ≤ ‖A n (x-P n x)‖ + ‖P n x-x‖ := norm_add_le _ _
    _ ≤ 2*‖P n x-x‖ := by
      have hAn := hA n (x-P n x)
      rw [norm_sub_rev x (P n x)] at hAn
      linarith

def continuousWindow (f : FourMomentum → ℂ) (hc : Continuous f) (n : ℕ) : C_c(FourMomentum,ℂ) where
  toContinuousMap := ⟨fun p => f p * (ballPlateau (n:ℝ) p : ℂ),
    hc.mul (Complex.continuous_ofReal.comp (map_continuous _))⟩
  hasCompactSupport' := by
    apply (ballPlateau (n:ℝ)).hasCompactSupport.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro p hp
    apply subset_closure
    change f p * (ballPlateau (n:ℝ) p : ℂ) ≠ 0 at hp
    exact fun h => hp (by rw [h,Complex.ofReal_zero,mul_zero])

theorem continuousWindow_error (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) (hc : Continuous f) :
    Tendsto (fun n => ∫ p, ‖f p-continuousWindow f hc n p‖^2 ∂actualLimitMeasure U S e he x) atTop (𝓝 0) := by
  let μ := actualLimitMeasure U S e he x
  letI := actualLimitMeasure_finite U S e he x
  obtain ⟨_,K,hK⟩ := hf
  have hk : 0 ≤ K := (norm_nonneg (f 0)).trans (hK 0)
  have ht : Tendsto (fun n => ∫ p, ‖f p-continuousWindow f hc n p‖^2 ∂μ) atTop
      (𝓝 (∫ _ : FourMomentum, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (2*K)^2)
    · intro n
      exact ((hc.sub (map_continuous (continuousWindow f hc n))).norm.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards with p
      have hh : ‖continuousWindow f hc n p‖ ≤ K := by
        change ‖f p*(ballPlateau (n:ℝ) p:ℂ)‖ ≤ K
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ballPlateau_bounds _ _).1]
        exact (mul_le_of_le_one_right (norm_nonneg _) (ballPlateau_bounds _ _).2).trans (hK p)
      have hle := (norm_sub_le (f p) (continuousWindow f hc n p)).trans (add_le_add (hK p) hh)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [mul_self_le_mul_self (norm_nonneg _) hle]
    · filter_upwards with p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (Classical.choose (exists_nat_ge ‖p‖))] with n hn
      have hnp : ‖p‖ ≤ (n:ℝ) :=
        (Classical.choose_spec (exists_nat_ge ‖p‖)).trans (by exact_mod_cast hn)
      have hball : p ∈ closedBall 0 (n:ℝ) := by simpa using hnp
      change (0:ℝ) = ‖f p-f p*(ballPlateau (n:ℝ) p:ℂ)‖^2
      simp [ballPlateau_one _ _ hball]
  simpa using ht

theorem actualBorelRead_continuous (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (hc : Continuous f) (hp : ∀ n, 0 < e n) :
    actualBorelRead U S e he f hf = readBounded U S e he f hf := by
  apply ContinuousLinearMap.ext
  intro x
  have h := actualBorelVector_unique U S e he x f hf (continuousWindow f hc)
    (continuousWindow_error U S e he x f hf hc)
  have hp' := ballPlateau_read_strong U S e he x hp
  have ht := (readBounded U S e he f hf).continuous.continuousAt.tendsto.comp hp'
  have hr (n : ℕ) : ccCplxRead U S e he (continuousWindow f hc n) =
      readBounded U S e he f hf * ccRead U S e he (ballPlateau (n:ℝ)) := by
    unfold ccCplxRead ccRead
    have hEq : ccCplxSymbol (continuousWindow f hc n) = fun p => f p*ccSymbol (ballPlateau (n:ℝ)) p := by
      funext p
      rfl
    rw [readBounded_congr U S e he (ccCplxSymbol_bounded _) (hf.product (ccSymbol_bounded _)) hEq]
    exact readBounded_product U S e he hf (ccSymbol_bounded _)
  have ht' : Tendsto (fun n => ccCplxRead U S e he (continuousWindow f hc n) x) atTop
      (𝓝 (readBounded U S e he f hf x)) := by
    apply ht.congr'
    filter_upwards with n
    rw [hr,ContinuousLinearMap.mul_apply]
    rfl
  exact tendsto_nhds_unique h ht'

theorem actualFullRead_character (x : FourMomentum) (hp : ∀ n, 0 < e n) :
    actualFullRead U S e he (translationWave x) = scaledTranslation U S e he x := by
  rw [actualFullRead_bounded U S e he _ (translationWave_bounded x)]
  have hc : Continuous (translationWave x) :=
    (timePhase_cont 1).comp (by fun_prop : Continuous (fun p : FourMomentum => x.1*p.1+⟪x.2,p.2⟫_ℝ))
  rw [actualBorelRead_continuous U S e he _ (translationWave_bounded x) hc hp,
    readBounded_eq U S e he _ _ 1 (fun p => (translationWave_norm x p).le)]
  exact auxRead_character U S e he x

theorem actualFullRead_one (hp : ∀ n, 0 < e n) :
    actualFullRead U S e he (fun _ => 1) = 1 := by
  have h : translationWave (0:FourMomentum) = fun _ => (1:ℂ) := by
    funext p
    simp [translationWave,timePhase]
  rw [← h,actualFullRead_character U S e he 0 hp,scaledTranslation_zero]

theorem actualFullRead_zero : actualFullRead U S e he (fun _ => 0) = 0 := by
  have hb : BoundedSymbol (fun _ => (0:ℂ)) := ⟨measurable_const,0,by simp⟩
  rw [actualFullRead_bounded U S e he _ hb]
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.zero_apply,actualBorelRead_apply]
  have h := actualBorelVector_bound U S e he x _ hb 0 (by simp)
  rw [zero_mul] at h
  by_contra hn
  exact (not_lt_of_ge h) (norm_pos_iff.mpr hn)


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.ballPlateau_read_strong
#print axioms XuGap.ActualUltraPreHilbert.continuousWindow_error
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_continuous
#print axioms XuGap.ActualUltraPreHilbert.actualFullRead_character
#print axioms XuGap.ActualUltraPreHilbert.actualFullRead_one
#print axioms XuGap.ActualUltraPreHilbert.actualFullRead_zero
end XuGap
