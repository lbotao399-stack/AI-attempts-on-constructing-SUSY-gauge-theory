import ChargeLimit.FluctIntegral

/-! Cancel the common volume power in the true coarse log ratio before passage to the limit. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

lemma positive (h : linkSq chord V < T.radius) (β : ℝ) : 0 < TreeHaar.density β c V := by
  apply (TreeHaar.exists_positive β L.valid V).mpr
  refine ⟨fill V (center V),TreeHaar.product V _,?_⟩
  have hq := support T h
  rw [amplitude,mul_one] at hq
  rw [Laplace.pointwise β L.valid,Laplace.integrand]
  exact mul_pos (Real.exp_pos _) (mul_pos hq (Real.exp_pos _))

lemma zero (N : ℕ+) : linkSq chord (1:GaugeField N) < T.radius :=
  (Gibbs.cold N).trans_lt T.radius_pos

lemma log_scaled (h : linkSq chord V < T.radius) (hb : 0 < β) :
    Real.log (scaled β c V) =
      Real.log ((Real.sqrt β)^dim (Free N)) + β * (Optimum.minimum V/4 - (Force.faces N).card) +
        Real.log (TreeHaar.density β c V) := by
  have hp := pow_pos (Real.sqrt_pos.mpr hb) (dim (Free N))
  rw [unscaled β L.valid,Real.log_mul (mul_pos hp (Real.exp_pos _)).ne' (positive T h β).ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]

lemma difference (h : linkSq chord V < T.radius) (hb : 0 < β) :
    β * (Laplace.rate β c V - Optimum.minimum V) =
      4 * (Real.log (scaled β c (1:GaugeField N)) - Real.log (scaled β c V)) := by
  rw [log_scaled T (zero T N) hb,log_scaled T h hb,cold,Laplace.rate]
  field_simp
  ring

end ChargeLimit.Fluctuation
