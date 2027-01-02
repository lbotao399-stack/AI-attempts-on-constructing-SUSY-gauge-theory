import RegionalLaw.Decay

/-! The microscopic law contains its actual collar at the original coupling. On its nonzero support every sorted plaquette is admitted, including for a vanishing massless vacuum weight. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)
variable [NeZero n] [NeZero m]
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {a b c : ℝ}
open scoped Matrix.Norms.L2Operator
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeAdjointPathLipschitz851 (fundamentalChordNorm)
variable (β : ℝ)

theorem admitted (U : Config n) (h : gaugeDensity β U ≠ 0) (q : Plaquette n) :
    TreeSlice.curvature U q < 1/120 := by
  have e := actual_plaquette_admitted β U h q.1 q.2.val.1 q.2.val.2 q.2.property
  rw [← plaquette_group_matrix,fundamentalChordNorm] at e
  rw [TreeSlice.curvature,← PhysicalComparison.chord_read]
  exact e

theorem support (U : Config n) (h : gaugeDensity β U ≠ 0) :
    energy U I ≤ (I.card:ℝ) / 14400 := by
  refine (Finset.sum_le_sum (fun q (_ : q ∈ I) => pow_le_pow_left₀
    (show 0 ≤ TreeSlice.curvature U q from Real.sqrt_nonneg _) (admitted β U h q).le 2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem local_cost (I : Finset (Plaquette n)) {v : Config n → ℝ}
    (hv : Integrable v (linkMeasure n)) (hn : 0 ≤ v)
    (hs : ∀ U, gaugeDensity β U = 0 → v U = 0) (ha : 0 ≤ a) :
    (∫ U, v U * test a I U ∂linkMeasure n) ≤
      Real.exp (a*(I.card/14400)) * ∫ U, v U ∂linkMeasure n := by
  rw [← integral_const_mul]
  refine integral_mono (mul hv (test_cont a I)) (hv.const_mul _) fun U => ?_
  dsimp only
  by_cases q : gaugeDensity β U = 0
  · rw [hs U q,zero_mul,mul_zero]
  rw [mul_comm (v U)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (support β U q) ha)) (hn U)

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.admitted
#print axioms XuGap.RegionalLaw.support
#print axioms XuGap.RegionalLaw.local_cost
