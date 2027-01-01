import ChargeLimit.SignedWindow

/-! Cubic logarithmic error for the signed prefactor, with an explicit secant bound. -/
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

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {B w : ι → ℝ}
  {U : (i : ι) → GaugeField (n i)}

open Fluctuation (gaugeForm response)
open Chart.Coordinates (total_small total_smul total_nonneg)
variable {τ : ι → ℝ} {X : (i : ι) → Tree.Links (n i)}

open Fluctuation (rateShift signedRateShift signedForm loopSecant signedSecant)
open Thermal.Vacuum (curvature)

theorem signed_ray (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ), t ≠ 0 →
      t^2 * Forest.mass A < δ →
      |signedSecant c (Tree.lift A) t - signedForm c N A A / 2| ≤
        C * (|t| * ComplexLink.length A) * Forest.mass A := by
  obtain ⟨δ,C,hd,hC,h⟩ := FreeHessian.gauge_ray hc
  obtain ⟨ε,D,he,hD,g⟩ := Massless.rate
  refine ⟨min δ ε,C+D,lt_min hd he,add_pos hC hD,?_⟩
  intro N A t ht hA
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hA
  have hv : |loopSecant c (Tree.lift A) t - gaugeForm c N A A / 2| ≤
      C * (|t| * ComplexLink.length A) * Forest.mass A := by
    apply (h A t ht hx).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ComplexLink.length_norm _) (abs_nonneg _)) hC.le)
      (total_nonneg A)
  obtain ⟨hu,hs⟩ := Fluctuation.diagonal hc A
  rw [Fluctuation.signed_secant,hs,← hu,sub_sub_sub_comm,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add hv (g A t ht hy))

theorem signed_cubic (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N), Forest.mass A < δ →
      |signedLoop c (Tree.lift A 1) - signedLoop c (1:GaugeField N) - signedForm c N A A / 2| ≤
        C * ComplexLink.length A * Forest.mass A := by
  obtain ⟨δ,C,hd,hC,h⟩ := signed_ray hc
  refine ⟨δ,C,hd,hC,?_⟩
  intro N A hA
  simpa only [signedSecant,one_pow,one_mul,div_one,abs_one] using
    h A 1 one_ne_zero (by simpa using hA)

end ChargeLimit.Saddle
