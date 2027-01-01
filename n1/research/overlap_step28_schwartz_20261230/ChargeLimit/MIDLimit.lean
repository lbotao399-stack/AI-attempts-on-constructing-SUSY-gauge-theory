import ChargeLimit.MIDAmplitude

/-! Measured slope over growing volumes, including arbitrary couplings and possible zeros of the probe. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ} {R : ℝ}

lemma amplitude (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : ∀ᶠ y in l, |τ y| * ((n y).val:ℝ)^3 ≤ R) :
    Tendsto (fun y => |τ y| * ((n y).val:ℝ)^2) l (𝓝 0) := by
  have h := tendsto_const_nhds (x:=R) |>.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [ht] with y hy
  have hp : 0 < ((n y).val:ℝ) := by exact_mod_cast (n y).pos
  rw [Function.comp_apply,le_div_iff₀ hp,mul_assoc,← pow_succ]
  exact hy

lemma slope {f : α → ℝ} {K C : ℝ} (hn : Tendsto (fun y => (n y).val) l atTop)
    (hf : ∀ᶠ y in l, |f y - K * Real.log (n y).val| ≤ C) :
    Tendsto (fun y => f y / Real.log (n y).val) l (𝓝 K) := by
  have hr : Tendsto (fun y => Real.log (n y).val) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hh := tendsto_const_nhds (x:=C) |>.div_atTop hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hf,hr.eventually (eventually_gt_atTop 0)] with y hy h₀
  rw [Real.norm_eq_abs,div_sub' h₀.ne',abs_div,abs_of_pos h₀,mul_comm (Real.log _)]
  exact div_le_div_of_nonneg_right hy h₀.le

theorem measured_limit (hc : IsCutoff c) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, 0 < b y) (ht : ∀ᶠ y in l, |τ y| * ((n y).val:ℝ)^3 ≤ R) :
    Tendsto (fun y => experiment (b y) c i j (n y) (τ y) / Real.log (n y).val)
      l (𝓝 (2/(3*Real.pi^2))) := by
  obtain ⟨δ,C,K,hd,_,hK,h⟩ := measured_log hc e
  apply slope (C:=C + K * R^2) hn
  filter_upwards [hb,ht,hn.eventually (eventually_ge_atTop 4),
    (amplitude hn ht).eventually (gt_mem_nhds hd)] with y hy ht hn hx
  exact (h hy hn hx).trans (by gcongr)

end ChargeLimit.HardStep
