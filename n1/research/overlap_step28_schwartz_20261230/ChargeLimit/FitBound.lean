import ChargeLimit.FitShift

/-! A nonasymptotic additive error around the fitted bare parameter in free logarithmic units. -/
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
variable {a₀ m d q z x : ℝ} {f : ℝ → ℝ}
variable {u : α → ℝ} {Q : ℝ}

lemma AffineBound.error (h : AffineBound f a m z d) (hx : a ≤ x) (he : f x = q)
    (hu : |m - 1| ≤ U) :
    |x - (q-z)| ≤ 2 * (d + |q-z| * U) := by
  have hh := h.estimate x hx
  rw [he] at hh
  have hg : |m * (x - (q-z))| ≤ d + |q-z| * U := by
    rw [show m*(x-(q-z)) = -(q-(x*m+z)) + (q-z)*(-(m-1)) by ring]
    refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [abs_mul,abs_of_pos h.pos] at hg
  linarith only [hg,mul_le_mul_of_nonneg_right h.slope (abs_nonneg (x - (q-z)))]

theorem Calibration.fit_error (h : Calibration c C δ B K M) (n₀ : 4 ≤ N.val)
    (ht : |t| * (N.val:ℝ)^2 ≤ δ) (hz : t ≠ 0) (e : i ≠ j) (p : Channel)
    (hx : β ∈ p.solutions c C i j N t q) :
    |β - (q - p.slope * Real.log N.val)| ≤
      2 * (readoutError B K N t + |q - p.slope * Real.log N.val| * (M * (|t| * N.val)^2)) := by
  obtain ⟨hf,hg,hw⟩ := h.ready n₀ ht hz i j e
  obtain ⟨hb,h₀,hv⟩ := hg β hx.1
  exact (hw p).error hx.1
    ((p.observed_iff h₀ hv (zero_lt_one.trans_le hb) hz n₀ e q).mpr hx.2) hf

end ChargeLimit.BoxLaw
