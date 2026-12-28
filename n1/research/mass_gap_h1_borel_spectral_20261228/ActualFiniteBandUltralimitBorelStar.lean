import XuGap.ActualFiniteBandUltralimitBorelRead
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem actualBorelRead_starLaw (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (hs : BoundedSymbol (fun p => star (f p))) (x y : Hilbert U S e he) :
    ⟪actualBorelRead U S e he f hf x,y⟫_ℂ =
      ⟪x,actualBorelRead U S e he (fun p => star (f p)) hs y⟫_ℂ := by
  obtain ⟨g,hg⟩ := actualCommonApprox_three U S e he x y x f hf
  have hx := actualBorelVector_unique U S e he x f hf g (hg x (Or.inl rfl))
  have hgy := hg y (Or.inr (Or.inl rfl))
  have hy' : Tendsto (fun n => ∫ p, ‖star (f p)-(star (g n)) p‖^2
      ∂actualLimitMeasure U S e he y) atTop (𝓝 0) := by
    apply hgy.congr'
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards with p
    change ‖f p-g n p‖^2 = ‖star (f p)-star (g n p)‖^2
    rw [← star_sub,norm_star]
  have hy := actualBorelVector_unique U S e he y (fun p => star (f p)) hs (fun n => star (g n)) hy'
  have hxl := hx.inner (𝕜 := ℂ) (tendsto_const_nhds (x := y))
  have hyl := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hy
  have heq (n : ℕ) : ⟪ccCplxRead U S e he (g n) x,y⟫_ℂ =
      ⟪x,ccCplxRead U S e he (star (g n)) y⟫_ℂ := by
    unfold ccCplxRead
    have hEq : ccCplxSymbol (star (g n)) = fun p => star (ccCplxSymbol (g n) p) := by
      funext p
      rfl
    have hb : BoundedSymbol (fun p => star (ccCplxSymbol (g n) p)) := by
      rw [← hEq]
      exact ccCplxSymbol_bounded _
    rw [readBounded_congr U S e he (ccCplxSymbol_bounded _) hb hEq]
    exact readBounded_starLaw U S e he (ccCplxSymbol_bounded _) hb x y
  exact tendsto_nhds_unique (hxl.congr' (Eventually.of_forall heq)) hyl


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_starLaw
end XuGap
