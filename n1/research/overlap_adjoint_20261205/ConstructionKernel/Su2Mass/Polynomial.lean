import Su2Mass.Families

/-! A single mass sequence, with thresholds depending on the external family. This includes sums whose number of terms grows with the volume. -/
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

theorem polynomial_endpoint (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (S : ∀ j, Set (R j).gaugeConfig) {J : ℕ → Type} (I : ∀ j, Finset (J j))
    (Q : ∀ j, J j → ActualU1FiniteSourceRequest (R j))
    (c : ∀ j, J j → (R j).gaugeConfig → ℂ) {K : ℝ} {q L : ℕ} (hK : 1 ≤ K)
    (h : ∀ᶠ j in atTop, ((I j).card:ℝ) ≤ K * ((R j).geometry.n:ℝ)^q ∧
      ∀ i ∈ I j, (Q j i).degree ≤ L ∧ Measurable (c j i) ∧ Measurable (Q j i).rows ∧
        ∀ U, gaugeDensity (R j).beta U ≠ 0 →
          ‖c j i U‖ ≤ K * ((R j).geometry.n:ℝ)^q ∧
          ∀ l, len ((Q j i).rows U l) ≤ K * ((R j).geometry.n:ℝ)^q) :
    let P := fun j => ∑ i ∈ I j, insertion (R j) (c j i) (Q j i).rows
    Tendsto (fun j => massVariation (R j) (P j) (S j)) atTop (𝓝 0) ∧
    Tendsto (fun j => testIntegral (R j) (temporaryMass (R j)) (P j) (S j) -
      testIntegral (R j) 0 (P j) (S j)) atTop (𝓝 0) :=
  (mass_endpoint R hn _ S (pow_nonneg (zero_le_one.trans hK) (L+2))
    (q:=q*(L+2)) (h.mono fun j hj => list_price (I j) (Q j) (c j) hK hj.1 hj.2)).2

theorem source_endpoint (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (Q : ∀ j, ActualU1FiniteSourceRequest (R j))
    (c : ∀ j, (R j).gaugeConfig → ℂ) (S : ∀ j, Set (R j).gaugeConfig)
    {K : ℝ} {q : ℕ} (hK : 0 ≤ K)
    (h : ∀ᶠ j in atTop, finiteTest (R j) 1 (insertion (R j) (c j) (Q j).rows) ∧
      testNorm (R j) 1 (insertion (R j) (c j) (Q j).rows) ≤ K * ((R j).geometry.n:ℝ)^q) :
    Tendsto (fun j => measured (R j) (temporaryMass (R j)) (Q j) (c j) (S j) -
      measured (R j) masslessTuning (Q j) (c j) (S j)) atTop (𝓝 0) := by
  have he := (mass_endpoint R hn _ S hK h).2.2
  exact he.congr' (.of_forall fun j => congrArg₂ (· - ·)
    (test_on_word _ (Q j) _ _) (test_on_word _ (Q j) _ _))

theorem residual_endpoint (R : ℕ → FixedRegulator)
    (hn : Tendsto (fun j => (R j).geometry.n) atTop atTop)
    (Q : ∀ j, ActualU1FiniteSourceRequest (R j))
    {K : ℝ} {q : ℕ} (hK : 0 ≤ K)
    (h : ∀ᶠ j in atTop, finiteTest (R j) 1 (insertion (R j) (fun _ => 1) (Q j).rows) ∧
      testNorm (R j) 1 (insertion (R j) (fun _ => 1) (Q j).rows) ≤ K * ((R j).geometry.n:ℝ)^q) :
    Tendsto (fun j => (temporaryStage (R j)).read (Q j).degree (Q j).rows -
      (R j).originalExpectation (Q j).degree (Q j).rows) atTop (𝓝 0) := by
  apply (source_endpoint R hn Q (fun _ _ => 1) (fun _ => Set.univ) hK h).congr'
  refine .of_forall fun j => congrArg₂ (· - ·) ?_ ?_
  · have h₁ := measured_residual (temporaryStage (R j)) (Q j)
    rw [(temporary_stage (R j)).2.1] at h₁
    exact h₁
  have h₀ := measured_residual (ActualU1ResidualStage.zeroRef (R j)) (Q j)
  rw [residual_zero_read] at h₀
  simpa only [ActualU1ResidualStage.zeroRef,ActualU1ResidualStage.mass,mul_zero,masslessTuning]
    using h₀

end XuGap.Su2Construction
end
