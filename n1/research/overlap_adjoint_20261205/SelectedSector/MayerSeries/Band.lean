import MayerSeries.Selection

/-! Specialize the same numerical window and small-coupling test as the finite-label comparison, on the original sector. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851
open Sprint19 ActualSelectedGramWindowBinding851
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate radius distance)
open ActiveLaw (Integrated)
open RatioWords (Matching Prepared)
open Filter Topology
variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {t r T ρ μ M : ℝ}

def Stage (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (ρ μ M : ℝ) : Prop :=
  let K := PhysicalWindows.absolute l ρ μ M + 1/(2*M)
  ∀ c : ℝ, 0 < c → ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r g : ℝ,
    (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r → c*g₀ ≤ g →
    ∃ hr : radius l ρ μ M ≤ r,
      let O := PhysicalWindows.roster l m r (by linarith [PhysicalWindows.threshold_le hr])
      let A := fullSelectedGram W Y
      let j := fullSelectedSource W Y
      let β := (((g^2)⁻¹ : ℝ) : ℂ)
      Integrated W Y O ∧ Matching W Y O ∧
        (∀ {J : Type} [Fintype J] [DecidableEq J] (loc : J ↪ Coordinate (l*m)),
          All A O j β g loc K) ∧ Active W Y O g K ∧ Normalized W Y O g

theorem stage (cmp : RatioWords.Comparison W Y ρ μ M) : Stage W Y ρ μ M := by
  intro c hc
  filter_upwards [cmp c 1 hc,self_mem_nhdsWithin] with g₀ ok h0
  intro r g low hg
  have pos := (mul_pos hc h0).trans_le hg
  obtain ⟨hr,i,matchW,_,joint⟩ := ok r g (((g^2)⁻¹ : ℝ) : ℂ) low hg
    (by rw [RatioWords.reciprocal pos,norm_one])
  let O := PhysicalWindows.roster l m r (by linarith [PhysicalWindows.threshold_le hr])
  have act : Active W Y O g (PhysicalWindows.absolute l ρ μ M + 1/(2*M)) :=
    by
      intro Γ _ lab
      exact @joint (↥W.active) Γ _ (fun x y => Subtype.instDecidableEq x y) _
        (Function.Embedding.subtype (· ∈ W.active)) lab
  refine ⟨hr,i,matchW,?_,act,normalized W Y O act pos i⟩
  intro J _ _ loc Γ _ lab
  exact joint loc lab

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.Stage
#print axioms XuGap.MayerSeries.stage
