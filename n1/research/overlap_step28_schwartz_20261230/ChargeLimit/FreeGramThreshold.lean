import ChargeLimit.FreeGramLoss
import ChargeLimit.TrackThreshold

/-! Any tracked regulator selection can retain the two powers and the vanishing of the opposite reading at subcritical weights. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

variable {d : ℕ → ℝ} {ζ : Stage → ℝ} {η q : ℝ} {y : Stage → ℂ}

theorem Decay.weighted (h : Decay F δ ε y) (hp : F.grid.FixedPeriods d ζ κ)
    (hb : 0 < F.base) (hq : q < 2-4*δ-2*ε) :
    Tendsto (fun x => (F.M x)^q * ‖y x‖) nested (𝓝 0) := by
  refine nested_of_limits _ ?_ (tendsto_const_nhds (x:=(0:ℝ)))
  filter_upwards [h,ratios hp hb] with i hi hm
  obtain ⟨C,_,hc⟩ := hi
  have he : 0 < -(q + (-2+4*δ+2*ε)) := by linarith
  have ht := (tendsto_rpow_neg_atTop he).comp hm
  simp only [neg_neg,Function.comp_def] at ht
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  refine squeeze_zero' ?_ ?_ ht'
  · filter_upwards [hm.eventually (eventually_gt_atTop 0)] with j hj
    exact mul_nonneg (Real.rpow_pos_of_pos hj _).le (norm_nonneg _)
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hc] with j hj hu
  rw [Real.rpow_add hj,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hj _).le

theorem threshold {P : (ℕ → Stage) → Prop} (ht : Track P)
    (hg : Growth F g α δ) (hy : Decay F δ ε y) (hp : F.grid.FixedPeriods d ζ κ)
    (hb : 0 < F.base) (hη : 0 < η) (hq : q < 2-4*δ-2*ε) :
    ∃ b, ∀ σ, Fine b σ → P σ ∧
      (∀ᶠ n in atTop, (F.M (σ n)) ^ (1-4*δ-η) ≤ ‖F.rawPair g α (σ n)‖) ∧
      (∀ᶠ n in atTop, ‖y (σ n)‖ ≤ (F.M (σ n)) ^ (-2+4*δ+2*ε+η)) ∧
      Tendsto (fun n => (F.M (σ n))^q * ‖y (σ n)‖) atTop (𝓝 0) :=
  (ht.both ((Track.eventual (hg.uniform hp hb hη)).both
    ((Track.eventual (hy.uniform hp hb hη)).both
      (Track.tendsto (hy.weighted hp hb hq))))).threshold

end ChargeLimit.FreeGram
