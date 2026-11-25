-- SPDX-License-Identifier: Apache-2.0
import OctoberFundedPhysicalSlope

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Stationary.Audience
open YM.WilsonStartup.Design YM.Push.Uniform YM.PhysicalNext.Repeat.Legato Filter Finset
open scoped Topology BigOperators

/-- The absolute one-loop remainder has a common price before choosing a run,
    color, cutoff or period. The second term is the measured finite-size error. -/
theorem absolute_determinant_step {G : Gauge} (h : G.Simple) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧ ∀ (R : Run G) (s k : ℕ) (i : G.ColorIndex),
      let S := R.family.S
      |fundedTransverseSlope R i s k + G.slopeConstant * Real.log (S.block s).val| ≤
        B + D * (((S.block s).val:ℝ)^7 / (S.side (s+1) k).val) := by
  obtain ⟨A,hA,bounds⟩ := bound_arbitrary firstClip G (by rfl) 1 zero_lt_one
  obtain ⟨B,_,hB,_,produce⟩ := stationary_measured G h 1 1 1 1 1 A
    zero_lt_one zero_lt_one zero_le_one zero_le_one zero_lt_one hA.le
  obtain ⟨D,hD,physical⟩ := physical_period_determinant G
  refine ⟨B,D,hB,hD,?_⟩
  intro R s k i S
  obtain ⟨α,finite,row,_,_⟩ := physical R (fun _ => i)
  obtain ⟨F,_,_,_,_,_,read,_,price,_⟩ := produce (S.block s) (S.side (s+1))
    (RG08.Flat.mesh_sides S (s+1)) (bed firstClip) firstClip (top G firstClip) 0
    (bounds A le_rfl 0 le_rfl) (attached firstClip) (spike_strip 1 1 1 (by simp))
    (by rfl) (fun n => level firstClip (by rfl) n le_rfl le_rfl)
    (fun _ => top_sworn firstClip (by rfl))
  have measured : Tendsto (fundedTransverseSlope R i s) atTop
      (𝓝 (alphaPay i (profitable F))) := by
    apply (read i).congr
    intro t
    simp only [fundedTransverseSlope,
      selected_transverse_exact R (s+1) t _ (inch_pos _),
      startup_transverse_exact firstClip (by rfl) _ (inch_pos _), S]
  have same := tendsto_nhds_unique (row s) measured
  calc
    _ = |(α s + G.slopeConstant * Real.log (S.block s).val) +
        (fundedTransverseSlope R i s k - α s)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add (by simpa only [same] using price i) (finite s k))

/-- The finite period can change from step to step. Every interval, including
    one starting at zero, has an absolute error with the original step count
    and a single summable finite-volume allowance for the entire schedule. -/
theorem absolute_determinant_intervals {G : Gauge} (h : G.Simple) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : Run G, ∃ E : ℝ, 0 ≤ E ∧
      ∀ (m n : ℕ) (i : ℕ → G.ColorIndex) (k : ℕ → ℕ), m ≤ n →
        |(∑ s ∈ Ico m n, fundedTransverseSlope R (i s) s (k s)) +
          G.slopeConstant * (R.family.S.scale n - R.family.S.scale m)| ≤ B * (n-m : ℕ) + E := by
  obtain ⟨B,D,hB,hD,step⟩ := absolute_determinant_step h
  refine ⟨B,hB,?_⟩
  intro R
  let S := R.family.S
  let w (s : ℕ) := D * (((S.block s).val:ℝ)^7 / (S.side (s+1) 0).val)
  have weights (s : ℕ) : 0 ≤ w s := by dsimp [w]; positivity
  have period (k : ℕ) : (S.period 0).val ≤ (S.period k).val := S.period_strict.monotone (Nat.zero_le k)
  have side (s k : ℕ) : (S.side (s+1) 0).val ≤ (S.side (s+1) k).val := by
    simpa only [Schedule.side,PNat.mul_coe] using Nat.mul_le_mul_right (S.denominator (s+1)).val (period k)
  have eventual := (block_power_over_side S R.family.path.levels.fits.mesh 7).1
  have finite : Summable w := by
    let cost (s k : ℕ) := D * (((S.block s).val:ℝ)^7 / (S.side (s+1) k).val)
    have bound : ∀ᶠ s in atTop, ∀ k : ℕ, |cost s k - 0| ≤
        D * (Real.exp (-(S.scale s/2)) / (S.period k).val) := by
      filter_upwards [eventual] with s hs
      intro k
      rw [sub_zero,abs_of_nonneg (show 0 ≤ cost s k by dsimp [cost]; positivity)]
      exact mul_le_mul_of_nonneg_left (hs k) hD.le
    have series := (physical_period_absolute_tails S cost (fun _ => 0) hD.le bound).1 (fun _ => 0)
    simpa only [sub_zero, show ∀ s, cost s 0 = w s from fun _ => rfl,
      abs_of_nonneg (weights _)] using series
  refine ⟨∑' s, w s,tsum_nonneg weights,?_⟩
  intro m n i k ordered
  have estimate (s : ℕ) : |fundedTransverseSlope R (i s) s (k s) +
      G.slopeConstant * Real.log (S.block s).val| ≤ B+w s := by
    apply (step R s (k s) (i s)).trans
    have positive : 0 < ((S.side (s+1) 0).val:ℝ) := by exact_mod_cast (S.side (s+1) 0).property
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (by positivity) positive (by exact_mod_cast side s (k s))) hD.le)
  have sumlogs : ∑ s ∈ Ico m n, Real.log (S.block s).val = S.scale n - S.scale m := by
    induction n, ordered using Nat.le_induction with
    | base => simp
    | succ t ht ih => rw [sum_Ico_succ_top ht,ih,Schedule.scale_succ]; ring
  calc
    _ = |∑ s ∈ Ico m n, (fundedTransverseSlope R (i s) s (k s) +
          G.slopeConstant * Real.log (S.block s).val)| := by
      rw [sum_add_distrib,← mul_sum,sumlogs]
    _ ≤ _ := (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun s _ => estimate s)).trans (by
      rw [sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm _ B]
      exact add_le_add le_rfl (finite.sum_le_tsum _ (fun j _ => weights j))))

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.absolute_determinant_step
#print axioms OctoberRecovery.Stationary.absolute_determinant_intervals
