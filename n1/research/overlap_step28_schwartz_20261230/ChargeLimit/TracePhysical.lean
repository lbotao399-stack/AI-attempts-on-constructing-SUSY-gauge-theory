import ChargeLimit.TraceStationary
import ChargeLimit.ProbeLog
import ChargeLimit.HarvestPath

/-! The exact normalized Laplace mass is the ratio of the two stationary surface integrals. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}
open Laplace.Probe (normalized normMass lnRate ln_eq)
open Fluctuation (rateShift shift)

lemma Setup.normalize (T : Setup c) (hb : 1 ≤ β) (hx : Fiber A X)
    (hp : ‖X‖ ≤ T.r/2) (hs : ∀ Z, Free Z → fderiv ℝ wilson X Z = 0)
    (hv : SmallLinks T.η (Tree.lift A 1))
    (he : Optimum.minimum (Tree.lift A 1) = 4 * wilson X) :
    normalized β c (Tree.lift A 1) =
      surface T.r β c X / surface T.r β c (0:Chart.Field N) := by
  obtain ⟨D,hD,h⟩ := T.fit.integrate T.profile N
  have h₁ := h β A X hx ((project_bound X).trans hp) hv
  have hf : Fiber (0:Tree.Links N) 0 := by simpa only [zero_smul] using fiber_scale hx 0
  have hu : SmallLinks T.η (Tree.lift (0:Tree.Links N) 1) := by
    rw [show Tree.lift (0:Tree.Links N) 1 = 1 from Fluctuation.coarse_zero N]
    intro e
    change Force.chord 1 ≤ _
    rw [Forest.su.unit]
    exact T.fit.scale.le
  have h₀ := h β 0 0 hf (by rw [map_zero,norm_zero]; exact (half_pos T.fit.pos).le) hu
  rw [show Tree.lift (0:Tree.Links N) 1 = 1 from Fluctuation.coarse_zero N] at h₀
  have ht := ((T.region hb).law N).positive T.fit.pos
  rw [T.fit.stationary_surface _ _ hp hs,T.fit.origin_surface,div_div_div_cancel_right₀ ht.ne',
    normalized,normMass,h₁,h₀,he,show 4 * wilson X / 4 = wilson X by ring,
    mul_left_comm (Real.exp _) D,mul_div_mul_left _ _ hD.ne']

end ChargeLimit.BoxLaw
