import ChargeLimit.DirectError
import ChargeLimit.DirectFamily

/-! Uniform tracking by the elementary inverse-coupling expression without minimizing over fine fields. -/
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

theorem DirectWindow.tracking (h : DirectWindow c C δ B K M) (hC : 0 < C) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y)
    (ha : ∀ᶠ y in l, |τ y| * ((n y).val:ℝ)^2 ≤ δ)
    (ht : Tendsto (fun y => (|τ y| * ((n y).val:ℝ)^3)^2 / b y) l (𝓝 0))
    (p : Channel) :
    Tendsto (fun y => p.secant (b y) c i j (n y) (τ y) / schurCost i j (n y) -
      (1 + p.slope * Real.log (n y).val / b y)) l (𝓝 0) := by
  have hx := (tendsto_const_nhds (x:=B)).div_atTop (in_band_top hC hn hb)
  have he := (hx.add (ht.const_mul K)).add (((area_to_length hn ha).pow 2).const_mul M)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hn.eventually (eventually_ge_atTop 4),hb,ha] with y hy hf hg
  rw [Real.norm_eq_abs]
  exact h.error hy hf hg e p

theorem DirectWindow.joint (h : DirectWindow c C δ B K M) (hC : 0 < C) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (p : Channel) :
    Tendsto (fun y => p.secant (b y) c i j (n y) (τ y) / schurCost i j (n y) -
      (1 + p.slope * Real.log (n y).val / b y)) l (𝓝 0) :=
  h.tracking hC e hn hb (amplitude_interval hd hn ht) (amplitude_to_coupling hC hn hb ht) p

end ChargeLimit.BoxLaw
