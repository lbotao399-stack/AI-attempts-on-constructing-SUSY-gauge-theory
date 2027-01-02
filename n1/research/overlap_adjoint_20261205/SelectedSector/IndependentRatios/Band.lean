import IndependentRatios.Local

/-! At the original coupling the complete ratio gas uses the physical support, one covariance and one normalization. The lower threshold guarantees the stated spatial range. -/
namespace XuGap.IndependentRatios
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
  ∀ α : ℝ, 0 ≤ α → ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ r : ℕ,
    (Real.log ((g^2)⁻¹))^2 / 2 ≤ r →
    ∃ hr : radius l ρ μ M ≤ r,
      let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
      Local (cell l m (AxialCopies.center l)) r W Y O g α (RatioGas.allowance σ K r)

theorem stage (hσ : 0 < PhysicalWindows.decay ρ μ M M)
    (can : RatioGas.Canonical W Y t ρ μ M)
    (n : ℕ) (range : ∀ r : ℕ, n ≤ r → ∀ hp : 0 ≤ (r:ℝ),
      LocalRatios.Range (cell l m (AxialCopies.center l)) r
        (actualSymCovariance (fullSelectedGram W Y) (roster l m r hp))) :
    Stage W Y ρ μ M := by
  intro α ha
  filter_upwards [can α ha,RatioWords.radii hσ n,self_mem_nhdsWithin] with g h s h0
  intro r hr
  obtain ⟨p,i,_,cap,b,_⟩ := h r hr
  let loc := Function.Embedding.subtype (· ∈ W.active)
  letI : DecidableEq (↥W.active) := fun x y => Subtype.instDecidableEq x y
  obtain ⟨a,u,_⟩ := @b (↥W.active) _ (fun x y => Subtype.instDecidableEq x y) loc
  have nr : n ≤ r := by exact_mod_cast (s r hr).1
  exact ⟨p,local_law W Y _ a h0 i _ (range r nr _) (cap.2 loc).1 ha u⟩

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.Stage
#print axioms XuGap.IndependentRatios.stage
