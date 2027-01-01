import ChargeLimit.LoopUniform

/-! Varying-period secants and relative errors for the nonlinear gauge loop. -/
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

theorem varying (hc : IsCutoff c) {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} {n : ι → ℕ+} {A : (i : ι) → Tree.Links (n i)}
    (hu : Tendsto u l (𝓝 0)) (hn : ∀ᶠ i in l, u i ≠ 0)
    (ha : ∀ᶠ i in l, Forest.mass (A i) ≤ R) :
    Tendsto (fun i => (gaugeLoop c (Tree.lift (A i) (u i)) - gaugeLoop c (1:GaugeField (n i))) /
      (u i)^2 - gaugeForm c (n i) (A i) (A i) / 2) l (𝓝 0) := by
  obtain ⟨δ,C,hd,hc',h⟩ := gauge_ray hc
  have he := ((hu.abs.mul_const (R+1)).const_mul C).mul_const R
  simp only [mul_zero,abs_zero,zero_mul] at he
  have hh := (hu.pow 2).mul_const R
  rw [zero_pow (by decide),zero_mul] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hn,ha,hh.eventually (gt_mem_nhds hd)] with i hn' ha' hr
  have hp := (total_nonneg _).trans ha'
  have hx : ‖A i‖ ≤ R+1 := by linarith only [total_norm (A i),ha',sq_nonneg (‖A i‖-1),hp]
  rw [Real.norm_eq_abs]
  apply (h (A i) _ hn' ((mul_le_mul_of_nonneg_left ha' (sq_nonneg _)).trans_lt hr)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hc'.le) ha' (total_nonneg _) (by positivity)

theorem relative (hc : IsCutoff c) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {ι : Type} {l : Filter ι} {n : ι → ℕ+} (A : (i : ι) → Tree.Links (n i)),
      (∀ᶠ i in l, 0 < Forest.mass (A i) ∧ Forest.mass (A i) < δ) →
      Tendsto (fun i => ‖A i‖) l (𝓝 0) →
      Tendsto (fun i => (gaugeLoop c (Tree.lift (A i) 1) - gaugeLoop c (1:GaugeField (n i)) -
        gaugeForm c (n i) (A i) (A i)/2) / Forest.mass (A i)) l (𝓝 0) := by
  obtain ⟨δ,C,hd,_,h⟩ := gauge_cubic hc
  refine ⟨δ,hd,?_⟩
  intro ι l n A hm ha
  have he := ha.const_mul C
  rw [mul_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hm] with i hv
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hv.1,div_le_iff₀ hv.1]
  exact h (A i) hv.2

end ChargeLimit.FreeHessian
