import XuGap.ActualSpectralPowerCore
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
section ActualSmoothGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

theorem actualN_pow_band_weight (x : T.resolution.smooth) (j m : ℕ) :
    (1+(j:ℝ))^m*‖T.resolution.band j x‖ ≤
      ‖T.resolution.band j (((actualN T)^m) x)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := actualEnergy_band_weighted_norm T (((actualN T)^m) x) j
    have hg : (1+(j:ℝ))*‖T.resolution.band j (((actualN T)^m) x)‖ ≤
        ‖T.resolution.band j ((actualN T) (((actualN T)^m) x))‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow]
      exact h
    rw [pow_succ',pow_succ',Module.End.mul_apply, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+(j:ℝ))).trans hg

theorem actualRapidBandMap_smooth_graph (A : ActualRapidBandMap T.resolution) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.resolution.smooth,
      ‖A.value T.resolution x‖ ≤ C * ‖(((actualN T)^m) x)‖ := by
  obtain ⟨C,m,hC,ha⟩ := A.size
  refine ⟨m+2,2*C,by positivity,fun x => ?_⟩
  let y := ((actualN T)^(m+2)) x
  have hweight (k : ℕ) : (1+(k:ℝ))^(m+2)*‖T.resolution.band k x‖ ≤ ‖y‖ :=
    (actualN_pow_band_weight T x k (m+2)).trans (by
      simpa using (T.resolution.band k).le_of_opNorm_le (T.resolution.contract k) (y:H))
  apply le_of_tendsto (A.value_tendsto T.resolution x).norm
  exact Eventually.of_forall fun n => by
    refine (norm_sum_le _ _).trans ?_
    have ht (k : ℕ) : ‖A.column k (T.resolution.band k x)‖ ≤
        (C*‖y‖)*(1/(1+(k:ℝ))^2) := by
      refine ((A.column k).le_of_opNorm_le (ha k) (T.resolution.band k x)).trans ?_
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left (hweight k) hC
      rw [pow_add] at h
      convert h using 1; ring
    exact (Finset.sum_le_sum fun k _ => ht k).trans ((band_series (by positivity) n).trans (by
      change 2*(C*‖y‖) ≤ (2*C)*‖y‖
      rw [mul_assoc]))

#print axioms XuGap.actualN_pow_band_weight
#print axioms XuGap.actualRapidBandMap_smooth_graph
end ActualSmoothGraph


end XuGap
