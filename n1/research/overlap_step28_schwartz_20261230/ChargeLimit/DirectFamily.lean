import ChargeLimit.DirectWindow

/-! Families allowed by a fixed chart radius and a volume-dependent inverse coupling. -/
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
variable {M E F : ℝ} {s : Bool}
variable {p : Channel}

lemma area_to_length (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : ∀ᶠ y in l, |τ y| * ((n y).val:ℝ)^2 ≤ δ) :
    Tendsto (fun y => |τ y| * (n y).val) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    ((tendsto_const_nhds (x:=δ)).div_atTop (tendsto_natCast_atTop_atTop.comp hn))
  filter_upwards [ht] with y hy
  have hp : 0 < ((n y).val:ℝ) := by exact_mod_cast (n y).pos
  rw [Function.comp_apply,le_div_iff₀ hp,mul_assoc,← pow_two]
  exact hy

lemma in_band_top (hC : 0 < C) (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y) :
    Tendsto b l atTop :=
  tendsto_atTop_mono' l hb ((log_period hn).const_mul_atTop hC)

lemma amplitude_to_coupling (hC : 0 < C) (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0)) :
    Tendsto (fun y => (|τ y| * ((n y).val:ℝ)^3)^2 / b y) l (𝓝 0) := by
  have hh := ht.div_const C
  rw [zero_div] at hh
  have hg := (log_period hn).eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [hg,hb] with y hy h
    exact div_nonneg (sq_nonneg _) ((mul_pos hC hy).le.trans h)
  filter_upwards [hg,hb] with y hy h
  rw [amplitudeRatio,div_div,mul_comm (Real.log _)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hC hy) h

end ChargeLimit.BoxLaw
