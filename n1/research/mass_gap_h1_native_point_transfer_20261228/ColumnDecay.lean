import D4Bridge.DecayPrice

/-!
# Removing the input window

We increase the fixed input cutoff by two at a time. The first window
contains zero. Smaller initial cutoffs follow by right restriction.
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

include he hD in
theorem column_rate (f : SpaceTest) (m : ℕ) :
    ∃ M : ℝ, ∀ j i : ℕ,
      (1+(j:ℝ))^2 * ‖screen S (e i) j * sample S e D f (j+2) m i‖ ≤ M := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 2
    · refine ⟨rate C p f 0,fun j i => ?_⟩
      have r := sample_rate S e D he hD f j 0 i
      simp only [screen,if_true,sub_zero,zero_add,mul_assoc,
        sample_right S e D he hD f _ le_rfl] at r
      rw [← sample_right S e D he hD f (j+2) hm i,← mul_assoc]
      refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans r
      exact (norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (S.cut_band _).contraction)
    · obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+2 := ⟨m-2,by omega⟩
      obtain ⟨M,hM⟩ := ih k (by omega)
      refine ⟨rate C p f k + M,fun j i => ?_⟩
      let A (n : ℕ) := screen S (e i) j * sample S e D f (j+2) n i
      have r : (1+(j:ℝ))^2 * ‖A (k+2) - A k‖ ≤ rate C p f k := by
        have t := sample_rate S e D he hD f j k i
        have sk : screen S (e i) k = S.cut (e i*((k+2:ℕ):ℝ)) - S.cut (e i*k) := by
          rw [screen, if_neg (show k ≠ 0 by omega)]
        rw [sk,mul_sub,
          mul_assoc, sample_right S e D he hD f _ le_rfl,
          mul_assoc, sample_right S e D he hD f _ (Nat.le_add_right k 2)] at t
        exact t
      have h' := norm_add_le (A (k+2) - A k) (A k)
      rw [sub_add_cancel] at h'
      refine (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans ?_
      rw [mul_add]
      exact add_le_add r (hM j i)

include he hD in
theorem step_rate (f : SpaceTest) (m : ℕ) :
    ∃ M : ℝ, ∀ j i : ℕ, dist (sample S e D f j m i) (sample S e D f (j+1) m i)
      ≤ M / (1+(j:ℝ))^2 := by
  obtain ⟨M,hM⟩ := column_rate S e D he hD f m
  refine ⟨M,fun j i => ?_⟩
  let a := e i*j
  let b := e i*((j+1:ℕ):ℝ)
  let c := e i*((j+2:ℕ):ℝ)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (he i).le
  have hbc : b ≤ c := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (he i).le
  have cut : S.slab a b * screen S (e i) j = S.slab a b := by
    change (S.cut b - S.cut a) * (S.cut c - (if j=0 then 0 else S.cut a)) =
      S.cut b - S.cut a
    rw [mul_sub,sub_mul,S.nested hbc,S.nested (hab.trans hbc)]
    split
    · rw [mul_zero,sub_zero]
    · rw [sub_mul,S.larger _ _ hab,S.nested le_rfl,sub_self,sub_zero]
  rw [dist_eq_norm,norm_sub_rev,le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ (hM j i)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have d := (norm_mul_le (S.slab a b)
    (screen S (e i) j * sample S e D f (j+2) m i)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (S.slab_norm _ _))
  rw [← mul_assoc,cut,JointSpectrum.slab,sub_mul] at d
  unfold a b at d
  rw [sample_left S e D he hD f (show j+1 ≤ j+2 by omega),
    sample_left S e D he hD f (show j ≤ j+2 by omega)] at d
  exact d

#print axioms XuGap.NativeSchwartz.column_rate
#print axioms XuGap.NativeSchwartz.step_rate
end XuGap.NativeSchwartz
