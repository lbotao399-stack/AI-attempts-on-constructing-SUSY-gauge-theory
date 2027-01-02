import GeneratedRatios.Stage

/-! Real comparison specialized at the exact physical coupling. Every finite selection is integrated on the single inherited principal law. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851
open Sprint19 ActualSelectedGramWindowBinding851
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate roster radius absolute distance)
open ActiveLaw (Integrated)
open WindowLog (Expansion)
open RatioWords (Matching Prepared)
open WindowJets (Family Spectral discrepancy)
open Filter Topology
variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {t r T ρ μ M : ℝ}

def RealStage (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (t ρ μ M : ℝ) : Prop :=
  let K := absolute l ρ μ M + 1/(2*M)
  ∀ c : ℝ, 0 < c → ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r g : ℝ,
    (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r → c*g₀ ≤ g →
    ∃ hr : radius l ρ μ M ≤ r,
      let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
      let A := fullSelectedGram W Y
      let j := fullSelectedSource W Y
      let β := (((g^2)⁻¹ : ℝ) : ℂ)
      Integrated W Y O ∧ Matching W Y O ∧
        (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (loc : ι ↪ Coordinate (l*m)),
          let Q := (ActualPrincipalGramSpectral851.actualWindow (actualSymCovariance A O) loc)⁻¹
          MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal
            ‖MagneticGrid.originalJoinedDensity944 (g^2 • Q) β z‖) = originalGaussianMeasure944 Q) ∧
        Components A O j β g t K

theorem real_stage (cmp : RatioWords.Comparison W Y ρ μ M) : RealStage W Y t ρ μ M := by
  intro c hc
  filter_upwards [cmp c 1 hc,self_mem_nhdsWithin] with g₀ ok h0
  intro r g low hg
  have pos := (mul_pos hc h0).trans_le hg
  obtain ⟨hr,w,m,cap,joint⟩ := ok r g (((g^2)⁻¹ : ℝ) : ℂ) low hg
    (by rw [RatioWords.reciprocal pos,norm_one])
  refine ⟨hr,w,m,?_,physical pos cap joint⟩
  intro ι _ _ loc
  exact real_measure (cap.2 loc).1.inv pos

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.RealStage
#print axioms XuGap.GeneratedRatios.real_stage
