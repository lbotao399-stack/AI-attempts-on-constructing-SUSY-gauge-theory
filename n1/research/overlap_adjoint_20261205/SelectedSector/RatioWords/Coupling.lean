import RatioWords.Physical

/-! The weak comparison band selects a common radius for the original covariance floor, all finite endpoint marginals and every injected word family. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851
open Sprint19 ActualSelectedGramWindowBinding851
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate roster radius absolute distance)
open ActiveLaw (Integrated exponent fill)
open WindowLog (mean energy Expansion)
open WindowJets (Family Spectral discrepancy)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {t r T ρ μ M : ℝ} (hr : 0 ≤ r)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X}
  {U : X → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
  {E : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
  (p : Family 0 u t 0 (distance l m (AxialCopies.center l)) ρ μ M M U E)
  (eq : U u = fullSelectedGram W Y)
  (hT : 0 ≤ T) (src : ∀ i, ‖fullSelectedSource W Y i‖ ≤ t*T)

def Comparison (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (ρ μ M : ℝ) : Prop :=
  let K := absolute l ρ μ M + 1/(2*M)
  ∀ c D : ℝ, 0 < c → ∀ᶠ g₀ : ℝ in 𝓝[>] 0,
    ∀ r g : ℝ, ∀ β : ℂ, (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        Integrated W Y O ∧ Matching W Y O ∧ Marginal (fullSelectedGram W Y) O M K ∧
        ∀ {J Γ : Type} [Fintype J] [DecidableEq J] [Fintype Γ]
          (loc : J ↪ Coordinate (l*m)) (lab : Γ ↪ RatioLabel (Coordinate (l*m)) J),
          Joint (fullSelectedGram W Y) O (fullSelectedSource W Y) β g loc lab K

include p eq hT src in
theorem comparison : Comparison W Y ρ μ M := by
  intro c D hc
  have hσ : 0 < PhysicalWindows.decay ρ μ M M :=
    div_pos (lt_min p.spec.positive p.spec.constants.1) (by norm_num)
  have hm := p.spec.gap.trans p.spec.high
  have hB := PhysicalWindows.absolute_nn p.spec
  have hk : 0 < absolute l ρ μ M + 1/(2*M) := by positivity
  filter_upwards [uniform hσ hk hc hT (PhysicalWindows.total_nn l (PhysicalWindows.decay ρ μ M M/2))
    M (absolute l ρ μ M) D (radius l ρ μ M)] with g₀ threshold
  intro r g β low hg hb
  obtain ⟨w,v⟩ := threshold r t g β low hg hb p.ht p.lt
  have hr : 0 ≤ r := by linarith [PhysicalWindows.threshold_le w]
  obtain ⟨_,i,x,a,_,b⟩ := prepare W Y hr p eq hT src w
  exact ⟨w,i,x,a,b β g v⟩

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.Comparison
#print axioms XuGap.RatioWords.comparison
