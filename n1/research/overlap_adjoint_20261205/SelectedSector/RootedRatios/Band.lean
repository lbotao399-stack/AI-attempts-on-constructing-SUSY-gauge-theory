import RootedRatios.Decay

/-! The same carrier, covariance, support radius and active-coordinate injection are used for normalization, separation and the ratio budget. -/
namespace XuGap.RootedRatios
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

open PhysicalWindows (cell)
def Stage (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (ρ μ M : ℝ) : Prop :=
  let K := absolute l ρ μ M + 1/(2*M)
  let σ := PhysicalWindows.decay ρ μ M M
  let π := cell l m (AxialCopies.center l)
  ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ r : ℕ, (Real.log ((g^2)⁻¹))^2 / 2 ≤ r →
    ∃ hr : radius l ρ μ M ≤ r,
      let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
      let L := RatioGas.allowance σ K r
      Controlled π r W Y O g L ∧ Observable π r W Y O g L ∧ Decay r W Y O g σ

theorem stage (hσ : 0 < PhysicalWindows.decay ρ μ M M)
    (can : RatioGas.Canonical W Y t ρ μ M) (u : IndependentRatios.Stage W Y ρ μ M) :
    Stage W Y ρ μ M := by
  let K := absolute l ρ μ M + 1/(2*M)
  filter_upwards [can 1 zero_le_one,u 1 zero_le_one,delay hσ K] with g h k n
  intro r hr
  obtain ⟨p,_,_,_,b,_⟩ := h r hr
  obtain ⟨_,m⟩ := k r hr
  let loc := Function.Embedding.subtype (· ∈ W.active)
  obtain ⟨a,v,_⟩ := @b (↥W.active) _ (fun x y => Subtype.instDecidableEq x y) loc
  have j := controlled W Y _ _ a m v
  have d := observable W Y _ _ m j
  exact ⟨p,j,d,decay W Y _ _ d v.1.le (n r hr)⟩

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.Stage
#print axioms XuGap.RootedRatios.stage
