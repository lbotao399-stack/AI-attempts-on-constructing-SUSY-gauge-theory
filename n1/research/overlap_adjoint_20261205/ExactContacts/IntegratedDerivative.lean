import ExactContacts.WilsonDerivative

/-!
# The exact inserted derivative, including the gauge support boundary
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb

theorem insertion_derivative (b : Geometry) (P : Bool) (β : ℝ)
    {F : Config b.n → ℝ} (u : Continuous F) :
    HasDerivAt (fun x => ∫ U, F U * weight P x U ∂linkMeasure b.n)
      (∫ U, F U * ((6*(b.n:ℝ)^4-deficit P U) * weight P β U) ∂linkMeasure b.n) β := by
  let Y := fun x (U : Config b.n) => F U * ((6*(b.n:ℝ)^4-deficit P U)*weight P x U)
  have h : Continuous (fun y : ℝ × Config b.n => Y y.1 y.2) :=
    (u.comp continuous_snd).mul
      ((continuous_const.sub ((deficit_continuous P).comp continuous_snd)).mul (joint b P))
  have f (x : ℝ) : Continuous (fun U => F U * weight P x U) := u.mul (weight_continuous b P x)
  have j : Continuous (Y β) :=
    h.comp ((continuous_const (y:=β)).prodMk continuous_id)
  obtain ⟨D,d⟩ := ((isCompact_closedBall β 1).prod (isCompact_univ (X:=Config b.n))).exists_bound_of_continuousOn
    h.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x U => F U * weight P x U) (F':=Y) (bound:=fun _ => D) zero_lt_one
    (.of_forall fun x => (f x).aestronglyMeasurable)
    ((f β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    j.aestronglyMeasurable (.of_forall fun U x w => ?_) (integrable_const D)
    (.of_forall fun U x _ => (weight_hasDeriv P x U).const_mul (F U))).2
  exact d (x,U) ⟨Metric.ball_subset_closedBall w,Set.mem_univ _⟩

theorem mass_derivative (b : Geometry) (P : Bool) (β : ℝ) :
    HasDerivAt (mass P b.n)
      (6*(b.n:ℝ)^4 * mass P b.n β - ∫ U, deficit P U * weight P β U ∂linkMeasure b.n) β := by
  have h := insertion_derivative b P β (continuous_const (y:=1))
  have i := weight_int b P β
  have j := ((deficit_continuous P).mul (weight_continuous b P β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  simp only [one_mul,sub_mul,integral_sub (i.const_mul _) j,integral_const_mul,weight_mass b] at h
  exact h

end ExactContacts.Curvature
