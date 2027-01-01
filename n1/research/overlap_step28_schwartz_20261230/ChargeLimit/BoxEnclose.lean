import ChargeLimit.BoxDensity

/-! One global integrable lower envelope, with an additive correction only needed away from the plateau. -/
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

open Asymptotic (Window)
variable {C : Constants} {G : Geometry} {D : Window E}

variable (H : Fits G ρ D) (Y : Model C A q)

include H Y in
lemma floor (hr : 0 < ρ) (hs : ρ ≤ C.r) (ht : 0 < t) (u : Space E) :
    D.w 0 * q 1 * Real.exp (-budget C E ρ) * heat A (1+drift G C*ρ) u ≤
      D.rescaled A q t u +
      D.w 0 * q 1 * Real.exp (-budget C E ρ) * Real.exp (-(loss G C * t^2 * ρ^2)) *
        heat A (1/2) u := by
  have hp := D.live
  have hq := Y.live
  rcases le_total ‖t⁻¹ • u‖ (G.p*ρ) with hu|hu
  · refine (inner H Y hs ht hu).trans (le_add_of_nonneg_right ?_)
    unfold heat
    positivity
  refine le_add_of_nonneg_of_le
    (mul_nonneg (amp_nonneg H Y (t⁻¹ • u)) (Real.exp_pos _).le) ?_
  rw [mul_assoc _ (Real.exp (-(loss G C * t^2 * ρ^2)))]
  exact mul_le_mul_of_nonneg_left (outside H Y hr ht hu) (by positivity)

lemma rescaled_int (D : Window E) (Y : Model C A q) (ht : 0 < t) :
    Integrable (D.rescaled A q t) := by
  obtain ⟨m,hm,h⟩ := D.amp_bound Y.cont
  exact ((Asymptotic.gaussian E (D.rate_pos Y.phase)).const_mul m).mono'
    (D.rescaled_measurable Y.phase Y.cont _).aestronglyMeasurable
    (Eventually.of_forall (D.dominates Y.phase hm h ht))

def centerMass (D : Window E) (A q : Links E → ℝ) := D.w 0 * q 1 * gaussianMass A

lemma center_pos (D : Window E) (Y : Model C A q) : 0 < centerMass D A q :=
  mul_pos (mul_pos D.live Y.live) Y.phase.integral_pos

end ChargeLimit.Saddle
