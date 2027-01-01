import ChargeLimit.DirectDensity

/-! Conversion from free Wilson units to the exact paired Schur energy in both physical channels. -/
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
namespace Channel
variable (p : Channel)

lemma convert (n₀ : 4 ≤ N.val) (e : i ≠ j)
    (h : |U - p.slope * Real.log N.val| ≤ E) :
    |U * (wilsonCost N / schurCost i j N) - p.slope * Real.log N.val| ≤
      E + (E + AxialSchur.slope) * AxialSchur.errorScale := by
  cases p
  · simp only [slope,zero_mul,sub_zero] at h ⊢
    obtain ⟨he,hp,hl⟩ := AxialSchur.correction (N:=N) (by omega) e
    have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
    have h₁ := AxialSchur.scale_pos
    have hs := AxialSchur.slope_pos
    have hv := hl.trans (div_le_self h₁.le (one_le_pow₀ hn))
    rw [he,abs_mul,abs_of_pos (add_pos one_pos hp),mul_add,mul_one]
    exact add_le_add h (mul_le_mul (h.trans (le_add_of_nonneg_right hs.le)) hv hp.le
      ((abs_nonneg _).trans (h.trans (le_add_of_nonneg_right hs.le))))
  exact AxialSchur.convert_scale (by omega) e h

end Channel

end ChargeLimit.BoxLaw
