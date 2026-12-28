import D4Bridge.FiniteRead

/-!
# A quantitative estimate on the actual uncut column

We first compare two finite output cutoffs, then test the error under
arbitrary integer energy cuts on the original Hilbert space. The upper
index can depend on the scale. The final rate cannot.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)

variable (f : SpaceTest) (F : ℕ → Module.End ℂ S.resolution.smooth)

private theorem telescope {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ j : ℕ, dist (a j) (a (j+1)) ≤ M/(1+(j:ℝ))^2)
    {n k : ℕ} (hnk : n ≤ k) :
    dist (a k) (a n) ≤ 2*M/(1+(n:ℝ)) - 2*M/(1+(k:ℝ)) := by
  induction k, hnk using Nat.le_induction with
  | base => rw [dist_self,sub_self]
  | succ k hk ih =>
    have s : M/(1+(k:ℝ))^2 ≤ 2*M/(1+(k:ℝ)) - 2*M/(1+((k+1:ℕ):ℝ)) := by
      push_cast
      have a : 0 < 1+(k:ℝ) := by positivity
      have b : 0 < 1+((k:ℝ)+1) := by positivity
      rw [div_sub_div _ _ a.ne' b.ne',div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hM (Nat.cast_nonneg (α := ℝ) k)) a.le]
    refine (dist_triangle (a (k+1)) (a k) (a n)).trans ?_
    rw [dist_comm (a (k+1)) (a k)]
    exact (add_le_add ((h k).trans s) ih).trans_eq (by ring)

omit [CompleteSpace H] in
private theorem pass_cut (i : ℕ) (hi : 0 < e i) (n : ℕ) (x : H) (K : ℝ)
    (h : ∀ k : ℕ, n ≤ k → ‖S.cut (e i*k) x‖ ≤ K) : ‖x‖ ≤ K := by
  apply le_of_tendsto (S.cut_tendsto x).norm
  filter_upwards with b
  obtain ⟨k,hk⟩ := exists_nat_gt ((b:ℝ)/e i)
  have hb : (b:ℝ) ≤ e i*((max n k:ℕ):ℝ) := by
    rw [mul_comm,← div_le_iff₀ hi]
    exact hk.le.trans (Nat.cast_le.mpr (le_max_right n k))
  have h' := (S.cut b).le_of_opNorm_le (S.cut_band b).contraction
    (S.cut (e i*((max n k:ℕ):ℝ)) x)
  rw [one_mul,← ContinuousLinearMap.mul_apply,S.nested hb] at h'
  exact h'.trans (h _ (le_max_left n k))

include he hD in
theorem uncut_rate (hF : Identifies S e D f F) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n i v,
      ‖originalUncutColumn S e F m i v - sample S e D f n m i v‖ ≤
        K/(1+(n:ℝ))*‖v‖ := by
  obtain ⟨M,hM⟩ := step_rate S e D he hD f m
  have h₀ : 0 ≤ M := by simpa using (dist_nonneg.trans (hM 0 0))
  refine ⟨2*M,by positivity,fun n i v => ?_⟩
  apply pass_cut S e i (he i) n
  intro k hnk
  rw [map_sub,← ContinuousLinearMap.mul_apply,
    show S.cut (e i*k) * sample S e D f n m i = sample S e D f n m i from by
      rw [← sample_left S e D he hD f hnk,← mul_assoc,
        S.larger _ _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnk) (he i).le)]]
  change ‖originalNativeFieldBlock S e F k m i v - sample S e D f n m i v‖ ≤ _
  rw [hF,← ContinuousLinearMap.sub_apply]
  apply ContinuousLinearMap.le_of_opNorm_le
  rw [← dist_eq_norm]
  exact (telescope (fun j => sample S e D f j m i) M h₀ (fun j => hM j i) hnk).trans
    (sub_le_self _ (by positivity))

#print axioms XuGap.NativeSchwartz.uncut_rate
end XuGap.NativeSchwartz
