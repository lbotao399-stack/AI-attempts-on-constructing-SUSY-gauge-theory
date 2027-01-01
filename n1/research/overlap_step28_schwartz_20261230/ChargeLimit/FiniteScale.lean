import ChargeLimit.FiniteDirection

/-! The exact growth condition on a family of amplitudes and its consequences for the chart. -/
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

def amplitudeRatio (N : ℕ+) (t : ℝ) := (|t| * (N.val:ℝ)^3)^2 / Real.log N.val

lemma log_period (hn : Tendsto (fun y => (n y).val) l atTop) :
    Tendsto (fun y => Real.log (n y).val) l atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)

lemma amplitude_small (n₀ : 2 ≤ N.val) (t : ℝ) :
    (|t| * (N.val:ℝ)^2)^2 ≤ amplitudeRatio N t := by
  have hn : (1:ℝ) < N.val := by exact_mod_cast (show 1 < N.val from n₀)
  have hx : Real.log N.val ≤ (N.val:ℝ)^2 :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans hn)).trans
      ((sub_le_self _ zero_le_one).trans (le_self_pow₀ hn.le (by decide)))
  rw [amplitudeRatio,le_div_iff₀ (Real.log_pos hn)]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (by ring)

lemma amplitude_area (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0)) :
    Tendsto (fun y => (|τ y| * ((n y).val:ℝ)^2)^2) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    ((hn.eventually (eventually_ge_atTop 2)).mono fun _ hy => amplitude_small hy _) ht

lemma amplitude_interval (hd : 0 < δ) (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0)) :
    ∀ᶠ y in l, |τ y| * ((n y).val:ℝ)^2 ≤ δ :=
  ((amplitude_area hn ht).eventually (gt_mem_nhds (sq_pos_of_pos hd))).mono
    fun _ hy => le_of_sq_le_sq (le_of_lt hy) hd.le

lemma amplitude_bounded (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : ∀ᶠ y in l, |τ y| * ((n y).val:ℝ)^3 ≤ W) :
    Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0) := by
  have hl := log_period hn
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x:=W^2)).div_atTop hl)
  · filter_upwards [hl.eventually (eventually_ge_atTop 0)] with y hy
    exact div_nonneg (sq_nonneg _) hy
  filter_upwards [ht,hl.eventually (eventually_ge_atTop 0)] with y h hy
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) hy

end ChargeLimit.BoxLaw
