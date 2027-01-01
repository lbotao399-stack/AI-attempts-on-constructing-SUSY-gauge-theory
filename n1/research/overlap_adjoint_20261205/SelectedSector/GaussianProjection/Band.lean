import GaussianProjection.Full

/-! Common comparison band. Every live selected coordinate set comes from this single active carrier, including in the finite generated component estimate. -/
namespace XuGap.GaussianProjection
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
open ActualPrincipalGramSpectral851 (actualWindow)
open ActiveLaw (active)
open MeasureTheory

def Projects {G : Type} [DecidableEq G] (s : Finset G) (C : Matrix G G ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (loc : ι ↪ G) (live : ∀ i, loc i ∈ s),
    Measure.map (fun z : s → ℝ => z ∘ lift loc live) (originalGaussianMeasure944 (active s C)⁻¹) =
      originalGaussianMeasure944 (actualWindow C loc)⁻¹

theorem projects {G : Type} [DecidableEq G] (s : Finset G) {C : Matrix G G ℝ} (p : C.PosDef) :
    Projects s C :=
  fun loc live => active_project loc live p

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
        Integrated W Y O ∧ Matching W Y O ∧ Projects W.active C ∧
          Full W.active A O j β g t (y*K)

theorem stage (v : GeneratedRatios.Stage W Y t ρ μ M)
    (prep : ∀ r, ∀ hr : radius l ρ μ M ≤ r,
      Prepared W Y t T ρ μ M (by linarith [PhysicalWindows.threshold_le hr])) :
    Stage W Y t ρ μ M := by
  intro c D y hc hy
  filter_upwards [v c D y hc hy,self_mem_nhdsWithin] with g₀ threshold h0
  intro r g β low hg hβ hpos le
  obtain ⟨hr,i,x,b⟩ := threshold r g β low hg hβ hpos le
  obtain ⟨_,p,_⟩ := (prep r hr).1
  exact ⟨hr,i,x,projects _ p,full p hpos ((mul_pos hc h0).trans_le hg) b⟩

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.Projects
#print axioms XuGap.GaussianProjection.projects
#print axioms XuGap.GaussianProjection.Stage
#print axioms XuGap.GaussianProjection.stage
