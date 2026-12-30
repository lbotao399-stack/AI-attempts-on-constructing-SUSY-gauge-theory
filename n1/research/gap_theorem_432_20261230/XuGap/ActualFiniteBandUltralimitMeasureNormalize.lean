import XuGap.ActualFiniteBandUltralimitCutCoherence
import XuGap.ActualFiniteBandUltralimitMeasureMass

noncomputable section

open Filter Topology Set Metric

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace XuGap

namespace ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem ballPlateau_read_cut (L : ℝ) (hL : 0 ≤ L) (hp : ∀ n, 0 < e n) :
    ccRead U S e he (ballPlateau L) * scaledCut U S e he L hL = scaledCut U S e he L hL := by
  let f := ccSymbol (ballPlateau L)
  let g := energySymbol L
  have hf : BoundedSymbol f := ccSymbol_bounded _
  have hg : BoundedSymbol g := energySymbol_bounded _
  have hc : readBounded U S e he g hg = scaledCut U S e he L hL := by
    rw [readBounded_eq U S e he _ _ 1 (energySymbol_unit L)]
    exact auxRead_cut U S e he L hL hp
  unfold ccRead
  change readBounded U S e he f hf * scaledCut U S e he L hL = _
  rw [← hc,← readBounded_product U S e he hf hg]
  unfold readBounded
  apply auxRead_future_eq
  intro p hcone
  by_cases h : p.1 ≤ L
  · have hnorm : ‖p‖ ≤ L := by
      change max ‖p.1‖ ‖p.2‖ ≤ L
      have hp0 : 0 ≤ p.1 := (norm_nonneg p.2).trans hcone
      exact max_le (by simpa [Real.norm_of_nonneg hp0] using h) (hcone.trans h)
    have hball : p ∈ closedBall 0 L := by simpa using hnorm
    simp [f,ccSymbol,ballPlateau_one L p hball]
  · simp [g,energySymbol,h]

theorem actualLimitMeasure_mass_lower (x : Hilbert U S e he) (hp : ∀ n, 0 < e n) :
    ENNReal.ofReal (‖x‖^2) ≤ actualLimitMeasure U S e he x univ := by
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
  have hlim : Tendsto (fun n => A n x) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hPn : Tendsto (fun n => P n x) atTop (𝓝 x) :=
      scaledCut_exhaust U S e he x
    have hd := (tendsto_iff_norm_sub_tendsto_zero.mp hPn).const_mul 2
    simp only [mul_zero] at hd
    apply squeeze_zero (fun n => norm_nonneg _) _ hd
    intro n
    calc
      ‖A n x-x‖ = ‖A n (x-P n x)+(P n x-x)‖ := by rw [map_sub,hAP]; abel_nf
      _ ≤ ‖A n (x-P n x)‖ + ‖P n x-x‖ := norm_add_le _ _
      _ ≤ 2*‖P n x-x‖ := by
        have hAn := hA n (x-P n x)
        rw [norm_sub_rev x (P n x)] at hAn
        linarith
  have hr : Tendsto (fun n => (⟪x,A n x⟫_ℂ).re) atTop (𝓝 (‖x‖^2)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hlim)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (x := x)]
    exact h
  have hμ : ∀ n, ENNReal.ofReal ((⟪x,A n x⟫_ℂ).re) ≤ actualLimitMeasure U S e he x univ := by
    intro n
    exact RealRMK.le_rieszMeasure_tsupport_subset (f := ballPlateau (n:ℝ))
      (PositiveLinearMap.mk₀ (scalarFunctional U S e he x) (scalarFunctional_nonneg U S e he x))
      (ballPlateau_bounds (n:ℝ)) (subset_univ _)
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr)
    (Eventually.of_forall hμ)

end ActualUltraPreHilbert

end XuGap
