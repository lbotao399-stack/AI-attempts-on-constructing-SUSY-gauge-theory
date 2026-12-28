import XuGap.SpectralBands
import XuGap.ActualSpectralEnergyGenerator
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H)
theorem actualSpectralBand_orthogonal (j k : ℕ) (x y : H) (h : j ≠ k) :
    ⟪T.resolution.band j x,T.resolution.band k y⟫_ℂ = 0 := by
  have hs : (fun p => star (sliceSymbol j p)) = sliceSymbol j := by
    funext p
    unfold sliceSymbol
    split <;> simp
  change ⟪T.read (sliceSymbol j) x,T.read (sliceSymbol k) y⟫_ℂ = 0
  rw [T.starLaw (slice_bounded j),hs,← ContinuousLinearMap.mul_apply,T.slice_mul,if_neg h,
    ContinuousLinearMap.zero_apply,inner_zero_right]

theorem actualSpectralBand_partial_norm (x : H) (n : ℕ) :
    ‖∑ k ∈ Finset.range n,T.resolution.band k x‖^2 =
      ∑ k ∈ Finset.range n,‖T.resolution.band k x‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,norm_add_sq (𝕜 := ℂ),ih]
    have h : ⟪∑ k ∈ Finset.range n,T.resolution.band k x,T.resolution.band n x⟫_ℂ = 0 := by
      rw [sum_inner]
      apply Finset.sum_eq_zero
      intro k hk
      exact actualSpectralBand_orthogonal T k n x x (Nat.ne_of_lt (Finset.mem_range.1 hk))
    rw [h,map_zero,mul_zero,add_zero]

theorem actualSpectralBand_partial_norm_le (x : H) (n : ℕ) :
    ∑ k ∈ Finset.range n,‖T.resolution.band k x‖^2 ≤ ‖x‖^2 := by
  rw [← actualSpectralBand_partial_norm T x n]
  by_cases h : n=0
  · simp [h]
  · have hn : 0 < n := Nat.pos_of_ne_zero h
    rw [← ContinuousLinearMap.sum_apply]
    change ‖T.resolution.slice n x‖^2 ≤ ‖x‖^2
    rw [← T.intervals n hn]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T.cut_band n).apply x) _

#print axioms XuGap.actualSpectralBand_orthogonal
#print axioms XuGap.actualSpectralBand_partial_norm
#print axioms XuGap.actualSpectralBand_partial_norm_le
end XuGap
