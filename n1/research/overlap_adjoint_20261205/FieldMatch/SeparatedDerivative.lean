import CrossUniform
import CrossDerivative
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Moving both sites after removing the intermediate cut

Differentiate on a smaller open interval of positive time. Uniform
convergence on its closure is applied to each differentiated order.
The external band may include only the vacuum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

open Metric

theorem cut_derivative_at (v w : V) (x y : FourMomentum) {t : ℝ}
    (ht : 0 < (x + t • y).1) (he : 0 ≤ e) (h : d ≤ e) :
    HasDerivAt (fun r : ℝ => ordered_cross C v w (x + r • y) d e)
      (ordered_cross C (euclideanD F y v) w (x + t • y) d e -
        ordered_cross C v (euclideanD F y w) (x + t • y) d e) t := by
  have a := cut_derivative C v w _ y ht he h
  have b := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact a :
    HasDerivAt (fun r : ℝ => ordered_cross C v w (x + t • y + r • y) d e)
      (ordered_cross C (euclideanD F y v) w (x + t • y) d e -
        ordered_cross C v (euclideanD F y w) (x + t • y) d e) (t-t))
  refine b.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  change ordered_cross C v w _ d e = ordered_cross C v w (x + t • y + (r-t) • y) d e
  rw [add_assoc,← add_smul,show t+(r-t) = r by ring]

theorem separated_derivative_at (v w : V) (x y : FourMomentum) {t : ℝ}
    (ht : 0 < (x + t • y).1) (hd : 0 ≤ d) :
    HasDerivAt (fun r : ℝ => separated_cross C v w (x + r • y) d)
      (separated_cross C (euclideanD F y v) w (x + t • y) d -
        separated_cross C v (euclideanD F y w) (x + t • y) d) t := by
  let X := fun r : ℝ => x + r • y
  have cont : Continuous X := by unfold X; fun_prop
  have h : ∀ᶠ r in 𝓝 t, (X t).1 / 2 < (X r).1 :=
    cont.fst.continuousAt.eventually (lt_mem_nhds (half_lt_self ht))
  obtain ⟨ρ,hρ,s⟩ := Metric.mem_nhds_iff.mp h
  have small {r} (hr : r ∈ closedBall t (ρ/2)) : (X t).1 / 2 < (X r).1 :=
    s (closedBall_subset_ball (half_lt_self hρ) hr)
  have pos {r} (hr : r ∈ ball t (ρ/2)) : 0 < (X r).1 :=
    (half_pos ht).trans (small (ball_subset_closedBall hr))
  have unif (a b : V) := (cross_uniform_on C a b d X cont (isCompact_closedBall t (ρ/2))
    ⟨t,mem_closedBall_self (half_pos hρ).le⟩ (half_pos ht) (fun r hr =>
      (small hr).le.trans (le_abs_self _))).mono ball_subset_closedBall
  have hd' := (unif (euclideanD F y v) w).sub (unif v (euclideanD F y w))
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun e r => ordered_cross C v w (X r) d e)
    isOpen_ball hd' ((eventually_ge_atTop d).mono fun _ he _ hr =>
      cut_derivative_at C v w x y (pos hr) (hd.trans he) he)
    (fun r hr => cross_limit C v w (X r) (pos hr).ne' d) (mem_ball_self (half_pos hρ))

theorem separated_derivative (v w : V) (x y : FourMomentum) (hx : 0 < x.1) (hd : 0 ≤ d) :
    HasDerivAt (fun r : ℝ => separated_cross C v w (x + r • y) d)
      (separated_cross C (euclideanD F y v) w x d - separated_cross C v (euclideanD F y w) x d)
      0 := by
  simpa only [zero_smul,add_zero] using separated_derivative_at C v w x y
    (t := 0) (by simpa using hx) hd

#print axioms XuGap.EnergyUnits.cut_derivative_at
#print axioms XuGap.EnergyUnits.separated_derivative_at
#print axioms XuGap.EnergyUnits.separated_derivative
end EnergyUnits
end XuGap
