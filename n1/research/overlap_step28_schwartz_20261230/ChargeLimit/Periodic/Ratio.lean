import ChargeLimit.Periodic.Det

/-! Relative determinants via a fixed left and right preconditioner. No huge determinant estimate for the unscaled matrix is needed. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {f : ℂ → ℂ} {R M : ℝ} {z : ℂ}
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {A B C D : Mat I I}
variable {F : ℂ → Mat I I}

def relative (F : ℂ → Mat I I) (z : ℂ) := (F z).det / (F 0).det

theorem normalized (hr : 0 < R) (h : C * F 0 * D = 1)
    (hF : DifferentiableOn ℂ (fun z => (F z).det) (ball 0 R))
    (hc : ∀ z ∈ ball (0:ℂ) R, ‖C * F z * D - 1‖ ≤ 1/2) :
    SafeDisk (relative F) R (Fintype.card I) ∧ ∀ z ∈ ball (0:ℂ) R, (F z).det ≠ 0 := by
  have ha := congrArg Matrix.det h
  rw [det_mul,det_mul,det_one] at ha
  have hb : (F 0).det ≠ 0 := by
    intro hh
    simp [hh] at ha
  have he (z : ℂ) : relative F z = (C * F z * D).det := by
    rw [relative,div_eq_iff hb,det_mul,det_mul]
    linear_combination -(F z).det * ha
  have hl (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : relative F z ≠ 0 := by
    rw [he]
    exact (near_one (hc z hz)).1.ne_zero
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨hr,hp,div_self hb,hF.div_const _,hl,fun z hz => ?_⟩,fun z hz hn => ?_⟩
  · rw [he]
    exact size_det (hc z hz)
  exact hl z hz (by rw [relative,hn,zero_div])

end ChargeLimit.VectorLoop.WindowBound
