import ChargeLimit.RatioEnvelope
import ChargeLimit.BoxCompare

/-! The quarter-coupling comparison required by the growing-dimensional Laplace bound holds for the true translated Wilson law. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

lemma to_scaled (hc : IsCutoff c) (V : GaugeField N) (ht : 0 < t) :
    total (energy V) (amplitude c V) t = scaled (t^2) c V := by
  rw [total,scaled,Real.sqrt_sq ht.le,Fluctuation.translate _ hc,mul_assoc]
  apply congrArg (t^dim (Free N) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [Asymptotic.damped,increment,Fluctuation.origin,mul_left_comm (Real.exp _),← Real.exp_add]
  congr 2
  ring

lemma scale_sqrt (hc : IsCutoff c) (V : GaugeField N) (hb : 0 < β) :
    total (energy V) (amplitude c V) (Real.sqrt β) = scaled β c V := by
  rw [to_scaled hc V (Real.sqrt_pos.mpr hb),Real.sq_sqrt hb.le]

theorem doubling (hc : IsCutoff c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ+} (V : GaugeField N),
      linkSq chord V < δ → Doubling (energy V) (amplitude c V) (Real.sqrt β) K := by
  obtain ⟨δ,B,hδ,hB,h⟩ := scaled_bound hc
  have ht : Tendsto (fun β : ℝ => β/4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  refine ⟨δ,2*B,hδ,by positivity,?_⟩
  filter_upwards [h,ht.eventually h,eventually_gt_atTop (0:ℝ)] with β hβ hd hb
  intro N V hv
  obtain ⟨hp,hq⟩ := hβ V hv
  obtain ⟨hf,hh⟩ := hd V hv
  rw [Doubling,scale_sqrt hc V hb,to_scaled hc V (half_pos (Real.sqrt_pos.mpr hb)),
    div_pow,Real.sq_sqrt hb.le,show (2:ℝ)^2 = 4 by norm_num]
  refine ⟨hp,(Real.log_le_log_iff hf (mul_pos (Real.exp_pos _) hp)).mp ?_⟩
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  change _ ≤ 2 * B * (m N:ℝ) + _
  change |Real.log (scaled (β/4) c V) - reference c N| ≤ _ at hh
  linarith only [(abs_le.mp hq).1,(abs_le.mp hh).2]

end ChargeLimit.Saddle
