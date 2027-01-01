import RatioSupport.Bounds

/-! Section 10.4 at order zero on all tagged physical rows, with the radius test chosen only from the displayed scalar constants. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open Filter Topology
open ActualNativeFaceSelectorBall851 Step17Source.Occupied.Marked
open ActualSelectedGramWindowBinding851 Sprint19
open PhysicalWindows (Coordinate cell radius roster absolute distance)
open WindowJets (Family)
variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {t T ρ μ M : ℝ}

def Stage (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (ρ μ M T : ℝ) : Prop :=
  let σ := PhysicalWindows.decay ρ μ M M
  0 < σ ∧ ∀ (H : ℕ) (α c D : ℝ), 0 ≤ α → 0 < c → ∀ᶠ g₀ : ℝ in 𝓝[>] 0,
    ∀ (r : ℕ) (g : ℝ) (β : ℂ), (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        ∀ {J : Type} [Fintype J] [DecidableEq J] (loc : J ↪ Coordinate (l*m)),
          Estimate (cell l m (AxialCopies.center l)) H r (fullSelectedGram W Y) O
            (fullSelectedSource W Y) β g loc α σ D c M (absolute l ρ μ M) T

theorem stage (hσ : 0 < PhysicalWindows.decay ρ μ M M) (ht : 0 ≤ t) (lt : t ≤ 1)
    (hT : 0 ≤ T) (prep : ∀ r, ∀ hr : radius l ρ μ M ≤ r,
      RatioWords.Prepared W Y t T ρ μ M (by linarith [PhysicalWindows.threshold_le hr])) :
    Stage W Y ρ μ M T := by
  refine ⟨hσ,?_⟩
  intro H α c D ha hc
  obtain ⟨L,p⟩ := eventually_atTop.mp (physical l hσ ha H D c M (absolute l ρ μ M) T)
  filter_upwards [RatioWords.radii hσ (max L (radius l ρ μ M)),self_mem_nhdsWithin] with g₀ band h0
  intro r g β low hg hβ
  obtain ⟨b,u⟩ := band _ low
  have hr := le_of_max_le_right b
  obtain ⟨_,_,_,_,v,_⟩ := prep _ hr
  refine ⟨hr,?_⟩
  intro O J _ _ loc
  exact estimate _ loc hc h0 hg hβ u ht lt hT v
    (p _ (le_of_max_le_left b) r rfl (AxialCopies.center l) loc)

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.Stage
#print axioms XuGap.RatioSupport.stage
