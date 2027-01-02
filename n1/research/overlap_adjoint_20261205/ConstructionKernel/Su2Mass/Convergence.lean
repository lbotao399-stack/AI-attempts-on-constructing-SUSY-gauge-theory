import Su2Mass.Rate

/-! The gauge events may depend arbitrarily on the cutoff. The integrand is the variation density against the original product Haar measure. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem event_variation {P : SourcePolynomial r} (S : Set r.gaugeConfig) (h : finiteTest r 1 P) :
    ‖testIntegral r (temporaryMass r) P S - testIntegral r 0 P S‖ ≤ massVariation r P S ∧
    massVariation r P S ≤ massPrice r * |temporaryMass r - 0| * testNorm r 1 P := by
  refine ⟨?_,variation (temporary_interval r) ⟨le_rfl,zero_le_one⟩ S h⟩
  rw [testIntegral,testIntegral,← MeasureTheory.integral_sub
    ((test_integrable _ h).div_const _).restrict ((test_integrable _ h).div_const _).restrict]
  exact norm_integral_le_integral_norm _

theorem mass_endpoint (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (P : ∀ j, SourcePolynomial (R j)) (S : ∀ j, Set (R j).gaugeConfig)
    {K : ℝ} {q : ℕ} (hK : 0 ≤ K)
    (h : ∀ᶠ j in atTop, finiteTest (R j) 1 (P j) ∧
      testNorm (R j) 1 (P j) ≤ K * ((R j).geometry.n:ℝ)^q) :
    (∀ᶠ j in atTop, massVariation (R j) (P j) (S j) ≤ K / ((R j).geometry.n:ℝ)) ∧
    Tendsto (fun j => massVariation (R j) (P j) (S j)) atTop (𝓝 0) ∧
    Tendsto (fun j => testIntegral (R j) (temporaryMass (R j)) (P j) (S j) -
      testIntegral (R j) 0 (P j) (S j)) atTop (𝓝 0) := by
  have hb : ∀ᶠ j in atTop, massVariation (R j) (P j) (S j) ≤ K / ((R j).geometry.n:ℝ) := by
    filter_upwards [h, hn.eventually (eventually_ge_atTop (q+1))] with j hj hj'
    exact (event_variation (S j) hj.1).2.trans (polynomial_rate _ hK hj' hj.2)
  have ht : Tendsto (fun j => massVariation (R j) (P j) (S j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop K)
      (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) hb
  exact ⟨hb,ht,tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => norm_nonneg _) (h.mono fun j hj => (event_variation (S j) hj.1).1))⟩

end XuGap.Su2Construction
end
