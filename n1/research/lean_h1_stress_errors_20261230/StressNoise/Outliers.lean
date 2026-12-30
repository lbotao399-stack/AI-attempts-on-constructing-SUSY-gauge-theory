import StressNoise.Perturb

/-! Vanishing error in natural density is equivalent to vanishing mean clipped error. No moment bound is needed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

theorem mean_to_density {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (h : tracks w (fun _ => 0)) {δ : ℝ} (hd : 0 < δ) :
    sparse {n | δ < w n} := by
  intro ε he
  filter_upwards [h (ε*δ) (mul_pos he hd)] with n hn
  simp only [Finset.sum_const_zero,sub_zero] at hn
  have hb : (∑ i ∈ Finset.range n, (if i ∈ {n | δ < w n} then (1:ℝ) else 0)) * δ ≤
      ∑ i ∈ Finset.range n, w i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      rw [one_mul]
      exact le_of_lt hi
    · rw [zero_mul]
      exact hw i
  rw [Finset.sum_boole] at hb
  apply le_of_mul_le_mul_right _ hd
  rw [mul_assoc]
  exact hb.trans ((le_abs_self _).trans hn)

theorem reliable_iff {u : ℕ → Triple} {q : ℕ → Curve} :
    reliable u q ↔ tracks (fun n => clippedError (u n) (q n)) (fun _ => 0) := by
  constructor
  · intro h
    refine density_tracks (fun _ => ⟨clipped_nonneg _ _,min_le_left _ _⟩)
      (fun _ => ⟨le_rfl,zero_le_one⟩) ?_
    intro δ hd
    refine sparse_down (h δ hd) ?_
    intro n hn ha
    change δ < |clippedError (u n) (q n) - 0| at hn
    rw [sub_zero,abs_of_nonneg (clipped_nonneg _ _)] at hn
    exact not_lt.mpr (min_le_of_right_le (max_le ha.1 (max_le ha.2.1 ha.2.2))) hn
  · intro h δ hd
    let d := min δ (1/2)
    have hd' : 0 < d := by unfold d; positivity
    have hd₁ : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine sparse_down (mean_to_density (fun _ => clipped_nonneg _ _) h hd') ?_
    intro n hn
    change d < clippedError (u n) (q n)
    change ¬ accurate (u n) (q n) δ at hn
    apply lt_of_not_ge
    intro he
    obtain ⟨ha,hb,hc⟩ := (accurate_iff (u n) (q n) hd₁).mp he
    exact hn ⟨ha.trans (min_le_left _ _),hb.trans (min_le_left _ _),hc.trans (min_le_left _ _)⟩

#print axioms XuGap.StressNoise.mean_to_density
#print axioms XuGap.StressNoise.reliable_iff

end XuGap.StressNoise
