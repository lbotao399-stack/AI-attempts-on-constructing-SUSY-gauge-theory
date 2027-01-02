import GeneratedRatios.Components

/-! One numerical band for all generated components, with the literal complex parameter and real comparison covariance. -/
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

def Stage (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (t ρ μ M : ℝ) : Prop :=
  let K := absolute l ρ μ M + 1/(2*M)
  ∀ c D y : ℝ, 0 < c → 0 < y → ∀ᶠ g₀ : ℝ in 𝓝[>] 0,
    ∀ r g : ℝ, ∀ β : ℂ, (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D → 0 < β.re → (β.re*g^2)⁻¹ ≤ y →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        Integrated W Y O ∧ Matching W Y O ∧
          Components (fullSelectedGram W Y) O (fullSelectedSource W Y) β g t (y*K)

theorem stage (p : Spectral (distance l m (AxialCopies.center l)) ρ μ M M)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hT : 0 ≤ T)
    (prep : ∀ r, ∀ hr : radius l ρ μ M ≤ r,
      Prepared W Y t T ρ μ M (by linarith [PhysicalWindows.threshold_le hr])) :
    Stage W Y t ρ μ M := by
  intro c D y hc hy
  have hσ : 0 < PhysicalWindows.decay ρ μ M M :=
    div_pos (lt_min p.positive p.constants.1) (by norm_num)
  have hm := p.gap.trans p.high
  have hB := PhysicalWindows.absolute_nn p
  have hk : 0 < y*(absolute l ρ μ M + 1/(2*M)) := by positivity
  have hS := PhysicalWindows.total_nn l (PhysicalWindows.decay ρ μ M M/2)
  filter_upwards [RatioWords.uniform hσ hk hc hT hS M (absolute l ρ μ M) D (radius l ρ μ M),
    self_mem_nhdsWithin] with g₀ threshold h0
  intro r g β low hg hβ hpos le
  obtain ⟨w,v⟩ := threshold r t g β low hg hβ ht lt
  obtain ⟨_,i,x,a,b,_⟩ := prep r w
  refine ⟨w,i,x,components ((mul_pos hc h0).trans_le hg) hpos a le ?_⟩
  intro ι γ _ _ _ loc lab
  exact RatioWords.small lab p.geometry hS (PhysicalWindows.volume _ (half_pos hσ)) b v

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Stage
#print axioms XuGap.GeneratedRatios.stage
