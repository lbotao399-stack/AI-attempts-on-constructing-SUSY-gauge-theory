import XuGap.ActualSpectralEnergyWeightedNorm
import XuGap.ActualSpectralPythagoras
import XuGap.ActualSchurFinite
noncomputable section
open Filter Topology
open scoped BigOperators InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualRapidBandMap_graph_energy (A : ActualRapidBandMap T.resolution)
    (b : ℕ → ℕ → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ j k, 0 ≤ b j k)
    (hr : ∀ j n, ∑ k ∈ Finset.range n,b j k ≤ C)
    (hc : ∀ k n, ∑ j ∈ Finset.range n,b j k ≤ D)
    (hblock : ∀ j k v, ‖T.resolution.band j (A.column k v)‖ ≤ b j k*(1+(k:ℝ))*‖v‖)
    (x : T.resolution.smooth) :
    ‖A.value T.resolution x‖^2 ≤ C*D*‖((x+actualEnergyGenerator T x:T.resolution.smooth):H)‖^2 := by
  let R := T.resolution
  let E : H := ((x+actualEnergyGenerator T x:T.resolution.smooth):H)
  let z (k : ℕ) := (1+(k:ℝ))*‖R.band k x‖
  have hz (n : ℕ) : ∑ k ∈ Finset.range n,z k^2 ≤ ‖E‖^2 := by
    refine le_trans (Finset.sum_le_sum (fun k hk => ?_)) (actualSpectralBand_partial_norm_le T E n)
    rw [show z k^2 = (1+(k:ℝ))^2*‖R.band k x‖^2 by unfold z; ring]
    exact actualEnergy_band_weighted_norm T x k
  have hfinite (n m : ℕ) : ∑ j ∈ Finset.range n,
      ‖R.band j (∑ k ∈ Finset.range m,A.column k (R.band k x))‖^2 ≤ C*D*‖E‖^2 := by
    refine le_trans ?_ (le_trans (actualSchurFinite (Finset.range n) (Finset.range m) b z C D
      (fun j _ k _ => hb j k) hC (fun j _ => hr j m) (fun k _ => hc k n))
      (mul_le_mul_of_nonneg_left (hz m) (mul_nonneg hC hD)))
    apply Finset.sum_le_sum
    intro j hj
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    simpa [z,mul_assoc] using hblock j k (R.band k x)
  have hout (n : ℕ) : ∑ j ∈ Finset.range n,‖R.band j (A.value R x)‖^2 ≤ C*D*‖E‖^2 := by
    have ht : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range n,
      ‖R.band j (∑ k ∈ Finset.range m,A.column k (R.band k x))‖^2)
      atTop (𝓝 (∑ j ∈ Finset.range n,‖R.band j (A.value R x)‖^2)) := by
      apply tendsto_finset_sum
      intro j hj
      exact (((R.band j).continuous.continuousAt.tendsto.comp (A.value_tendsto R x)).norm.pow 2)
    exact le_of_tendsto ht (Eventually.of_forall (hfinite n))
  have hlim := (R.exhaustive (A.value R x)).norm.pow 2
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n => by
    rw [actualSpectralBand_partial_norm T]
    exact hout n

#print axioms XuGap.actualRapidBandMap_graph_energy
end XuGap
