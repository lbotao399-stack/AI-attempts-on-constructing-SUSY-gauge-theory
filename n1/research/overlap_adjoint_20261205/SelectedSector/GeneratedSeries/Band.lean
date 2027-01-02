import GeneratedSeries.History

/-! Intersect the small-coupling tests of the original ratio family and the scaled complex integral. The unscaled ceiling controls label summability. -/
namespace XuGap.GeneratedSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851
open Sprint19 ActualSelectedGramWindowBinding851
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate radius distance roster absolute)
open ActiveLaw (Integrated)
open RatioWords (Matching Prepared)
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
        let A := fullSelectedGram W Y
        let j := fullSelectedSource W Y
        let C := actualSymCovariance A O
        Integrated W Y O ∧ Matching W Y O ∧ GaussianProjection.Projects W.active C ∧
          (∀ {J : Type} [Fintype J] [DecidableEq J] (loc : J ↪ Coordinate (l*m)),
            MayerSeries.All A O j β g loc K) ∧
          GeneratedRatios.Components A O j β g t (y*K) ∧
          Series W.active A O j β g t (y*K)

theorem stage (v : GeneratedRatios.Stage W Y t ρ μ M)
    (u : RatioWords.Comparison W Y ρ μ M)
    (prep : ∀ r, ∀ hr : radius l ρ μ M ≤ r,
      Prepared W Y t T ρ μ M (by linarith [PhysicalWindows.threshold_le hr])) :
    Stage W Y t ρ μ M := by
  intro c D y hc hy
  filter_upwards [v c D y hc hy,u c D hc,self_mem_nhdsWithin] with g₀ threshold control h0
  intro r g β low hg hβ hpos le
  obtain ⟨hr,i,x,b⟩ := threshold r g β low hg hβ hpos le
  obtain ⟨_,p,_⟩ := (prep r hr).1
  obtain ⟨_,_,_,cap,all⟩ := control r g β low hg hβ
  have w := mul_pos hy cap.1
  refine ⟨hr,i,x,GaussianProjection.projects _ p,?_,b,series p hpos
    ((mul_pos hc h0).trans_le hg) w b (D:=PhysicalWindows.absolute l ρ μ M + 1/(2*M)) ?_⟩
  · intro J _ _ loc Γ _ lab
    exact all loc lab
  intro J _ _ loc Γ _ lab
  exact all loc lab

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.Stage
#print axioms XuGap.GeneratedSeries.stage
