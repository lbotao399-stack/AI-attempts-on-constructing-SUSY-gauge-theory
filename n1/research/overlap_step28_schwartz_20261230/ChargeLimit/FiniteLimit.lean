import ChargeLimit.FiniteScale
import ChargeLimit.FiniteWindow

/-! The signed and gauge slopes along any subcritical amplitude family on the logarithmic band. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}

lemma finite_slope {f : α → ℝ} {q : ℝ} (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (hf : ∀ᶠ y in l, |f y - q * Real.log (n y).val| ≤ B + K * (|τ y| * ((n y).val:ℝ)^3)^2) :
    Tendsto (fun y => f y / Real.log (n y).val) l (𝓝 q) := by
  have hl := log_period hn
  have hh := ((tendsto_const_nhds (x:=B)).div_atTop hl).add (ht.const_mul K)
  rw [mul_zero,add_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hf,hl.eventually (eventually_gt_atTop 0)] with y hy h₀
  rw [Real.norm_eq_abs,div_sub' h₀.ne',abs_div,abs_of_pos h₀,mul_comm (Real.log _),
    amplitudeRatio,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hy h₀.le

theorem FiniteReadings.joint (h : FiniteReadings c C δ B K) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0)) :
    (∀ᶠ y in l, Live (b y) c i j (n y) (τ y)) ∧
    Tendsto (fun y => measuredGauge (b y) c i j (n y) (τ y) / Real.log (n y).val) l (𝓝 0) ∧
    Tendsto (fun y => measuredSigned (b y) c i j (n y) (τ y) / Real.log (n y).val)
      l (𝓝 (2/(3*Real.pi^2))) := by
  have hg := (hn.eventually (eventually_ge_atTop 4)).and (hb.and (amplitude_interval hd hn ht))
  refine ⟨hg.mono fun _ hy => ((h hy.1 hy.2.1 hy.2.2).2 i j e).1,
    finite_slope (B:=B) (K:=K) hn ht ?_,finite_slope (B:=B) (K:=K) hn ht ?_⟩
  · filter_upwards [hg] with y hy
    simpa only [zero_mul,sub_zero] using ((h hy.1 hy.2.1 hy.2.2).2 i j e).2.1
  exact hg.mono fun _ hy => ((h hy.1 hy.2.1 hy.2.2).2 i j e).2.2

end ChargeLimit.BoxLaw
