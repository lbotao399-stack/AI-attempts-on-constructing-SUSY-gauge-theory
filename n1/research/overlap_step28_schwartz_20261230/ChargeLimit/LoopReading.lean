import ChargeLimit.LoopCoarse

/-! A period-independent error on secants of the gauge potential identifies the leading term. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open TraceBound (rows cols)

variable {P : ℝ}

open Chart.Coordinates (classical data)
open Fluctuation (gaugeLoop gaugeForm)

open Chart.Bounds.Modulus (budget budget_pos opt_bound)
open Chart.Coordinates (total_nonneg total_smul total_norm)
open Fluctuation (coarse gaugePotential)

open SecondVariation (read)

theorem secants (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ), t ≠ 0 →
      t^2 * Forest.mass A < δ →
      |read (gaugePotential c) A t - leading c A| ≤ C * (|t| * ‖A‖) * Forest.mass A := by
  obtain ⟨δ,C,hd,hc',h⟩ := coarse_estimate hc
  refine ⟨δ,C,hd,hc',?_⟩
  intro N A t ht hm
  have he := h (t • A) (by rwa [total_smul])
  rw [leading_smul,norm_smul,Real.norm_eq_abs,total_smul] at he
  have hp := sq_pos_of_ne_zero ht
  rw [SecondVariation.read,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact he.trans_eq (by ring)

theorem identify_leading (hc : IsCutoff c) (A : Tree.Links N) :
    leading c A = gaugeForm c N A A / 2 := by
  obtain ⟨δ,C,hd,_,h⟩ := secants hc
  have hu := ThermalJet.punctured
  have he := (((hu.abs.mul_const ‖A‖).const_mul C).mul_const (Forest.mass A))
  simp only [abs_zero,zero_mul,mul_zero] at he
  have hh := (hu.pow 2).mul_const (Forest.mass A)
  rw [zero_pow (by decide),zero_mul] at hh
  have hl : Tendsto (read (gaugePotential c) A) (𝓝[≠] 0) (𝓝 (leading c A)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [self_mem_nhdsWithin,hh.eventually (gt_mem_nhds hd)] with t ht hm
    rw [Real.norm_eq_abs]
    exact h A t ht hm
  exact tendsto_nhds_unique hl (SecondVariation.ray (Fluctuation.gauge_smooth hc N)
    (Fluctuation.gauge_zero hc N) A)

end ChargeLimit.FreeHessian
