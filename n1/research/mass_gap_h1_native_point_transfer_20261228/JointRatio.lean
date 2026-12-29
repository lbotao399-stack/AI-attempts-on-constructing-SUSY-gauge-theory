import D4Bridge.PeriodMark
import D4Bridge.OrderedFloor

/-! A cofinal bound for the sum of the compensated numerators. The denominator and both cutoff events are shared by every term. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

theorem cutoff_ratio
    {R : Type*} [Fintype R] (κ δ G : ℝ) (hk : 0 < κ) (hd : 0 < δ)
    (g d vac : ℕ → ℕ → ℝ) (pair : R → ℕ → ℕ → ℝ)
    (good : ∀ᶠ n in atTop, ∃ᶠ k in atTop, g n k ≤ G ∧ d n k ≤ κ / 2)
    (raw : ∀ᶠ n in atTop, ∀ᶠ k in atTop, 0 < vac n k ∧
      δ * (κ - d n k) * Real.exp (-(g n k)) * vac n k ≤ ∑ j, pair j n k)
    (r : R → ℕ → ℝ)
    (cut : ∀ᶠ n in atTop, ∀ j, Tendsto (fun k => pair j n k / vac n k) atTop (𝓝 (r j n))) :
    ∀ᶠ n in atTop, δ * (κ / 2) * Real.exp (-G) ≤ ∑ j, r j n := by
  filter_upwards [good,raw,cut] with n bg br bc
  have hlim := tendsto_finset_sum Finset.univ (fun j _ => bc j)
  by_contra! hbad
  obtain ⟨k, ⟨hg,hf⟩, ⟨hz,hl⟩, hlt⟩ :=
    (bg.and_eventually (br.and (hlim.eventually (gt_mem_nhds hbad)))).exists
  apply (not_le.mpr hlt)
  rw [← Finset.sum_div]
  apply (le_div_iff₀ hz).mpr
  apply le_trans _ hl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : κ/2 ≤ κ - d n k) hd.le)
      (Real.exp_le_exp.mpr (neg_le_neg hg)) (Real.exp_pos _).le
      (mul_nonneg hd.le (by linarith))) hz.le

theorem joint_ratio
    {R : Type*} [Fintype R] (κ δ G : ℝ) (hk : 0 < κ) (hd : 0 < δ)
    (g d vac : ℕ → ℕ → ℝ) (pair : R → ℕ → ℕ → ℝ)
    (good : ∀ᶠ n in atTop, ∃ᶠ k in atTop, g n k ≤ G ∧ d n k ≤ κ / 2)
    (raw : ∀ᶠ n in atTop, ∀ᶠ k in atTop, 0 < vac n k ∧
      δ * (κ - d n k) * Real.exp (-(g n k)) * vac n k ≤ ∑ j, pair j n k)
    (r : R → ℕ → ℝ)
    (cut : ∀ᶠ n in atTop, ∀ j, Tendsto (fun k => pair j n k / vac n k) atTop (𝓝 (r j n)))
    (mass : R → ℝ) (hn : ∀ j, 0 ≤ mass j) {ξ : ℂ}
    (limit : ∀ j, Tendsto (fun n => (r j n : ℂ)) atTop (𝓝 (ξ * (mass j : ℂ)))) :
    0 < ∑ j, mass j ∧ δ * (κ / 2) * Real.exp (-G) / (∑ j, mass j) ≤ ξ.re ∧
      0 < ξ.re ∧ ξ.im = 0 := by
  have h := cutoff_ratio κ δ G hk hd g d vac pair good raw r cut
  have b : 0 < δ * (κ / 2) * Real.exp (-G) := by positivity
  have c : Tendsto (fun n => ((∑ j, r j n : ℝ) : ℂ)) atTop
      (𝓝 (ξ * ((∑ j, mass j : ℝ) : ℂ))) := by
    simpa only [Complex.ofReal_sum,Finset.mul_sum] using
      tendsto_finset_sum Finset.univ (fun j _ => limit j)
  simpa only [one_mul] using
    NativeWardScalar947.actual_roster_complex_lower (pFilter := atTop)
      (fun n => ∑ j, r j n) _ _ 1 (Finset.sum_nonneg fun j _ => hn j) b
      one_pos ξ ξ rfl (by simpa only [div_one] using h) c

#print axioms XuGap.NativeSchwartz.cutoff_ratio
#print axioms XuGap.NativeSchwartz.joint_ratio
end XuGap.NativeSchwartz
