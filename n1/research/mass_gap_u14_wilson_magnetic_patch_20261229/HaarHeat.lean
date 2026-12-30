import WilsonPatch.HaarRotation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Differentiation of the one-link average on the normalized group
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


theorem on_group {f : SU2 → ℝ} (h : Continuous f) : Integrable f gaugeHaar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem group_deriv {f g : ℝ → SU2 → ℝ}
    (a : ∀ t, Continuous (f t)) (b : Continuous (Function.uncurry g))
    (e : ∀ t u, HasDerivAt (fun x => f x u) (g t u) t) (r : ℝ) :
    HasDerivAt (fun x => ∫ u, f x u ∂gaugeHaar) (∫ u, g r u ∂gaugeHaar) r := by
  have c : Continuous (g r) := b.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,hK⟩ := ((isCompact_closedBall r 1).prod (isCompact_univ (X:=SU2))).exists_bound_of_continuousOn
    b.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g)
    (bound:=fun _ => K) one_pos
    (Eventually.of_forall fun t => (a t).aestronglyMeasurable) (on_group (a r))
    c.aestronglyMeasurable
    (Eventually.of_forall fun u t ht => hK (t,u) ⟨Metric.ball_subset_closedBall ht,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun u t _ => e t u)).2

def heat (β : ℝ) (u : SU2) := Real.exp (β*(scalar u - 1))

def meanHeat (β : ℝ) := ∫ u, heat β u ∂gaugeHaar

def meanSlope (β : ℝ) := ∫ u, heat β u * (scalar u - 1) ∂gaugeHaar

theorem heat_cont (β : ℝ) : Continuous (heat β) :=
  (continuous_const.mul (continuous_scalar.sub continuous_const)).rexp

theorem mean_deriv (β : ℝ) : HasDerivAt meanHeat (meanSlope β) β := by
  refine group_deriv (f:=heat) (g:=fun t u => heat t u * (scalar u-1)) heat_cont ?_ ?_ β
  · have c : Continuous (fun p : ℝ × SU2 => scalar p.2 - 1) :=
      (continuous_scalar.comp continuous_snd).sub continuous_const
    exact (continuous_fst.mul c).rexp.mul c
  · intro t u
    simpa [heat] using ((hasDerivAt_id' t).mul_const (scalar u - 1)).exp

theorem mean_nonneg (β : ℝ) : 0 ≤ meanHeat β :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem mean_zero : meanHeat 0 = 1 := by simp [meanHeat, heat]

theorem scalar_le (u : SU2) : scalar u ≤ 1 := by
  rw [← sub_nonneg]
  have e := ActualU1GaugeAdmissionU01.fundamental_trace_le u
  rw [scalar_real] at e
  linarith

theorem heat_le (β : ℝ) (p : 0 ≤ β) (u : SU2) : heat β u ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr (scalar_le u)))

theorem plane_heat (c : CollarConstant) (β : ℝ) (u : SU2) :
    plaquetteWeight β (fundamental u) ≤ level β * heat β u := by
  have a : level β * heat β u = Real.exp (β/2 * traceReal (fundamental u)) * collar 1 := by
    rw [level,heat,scalar_real,mul_right_comm,←Real.exp_add]
    congr 2
    ring
  rw [a,plaquetteWeight]
  exact mul_le_mul_of_nonneg_left (c.bound u).1 (Real.exp_pos _).le

#print axioms XuGap.MagneticGrid.WilsonPatch.on_group
#print axioms XuGap.MagneticGrid.WilsonPatch.group_deriv
#print axioms XuGap.MagneticGrid.WilsonPatch.heat
#print axioms XuGap.MagneticGrid.WilsonPatch.meanHeat
#print axioms XuGap.MagneticGrid.WilsonPatch.meanSlope
#print axioms XuGap.MagneticGrid.WilsonPatch.heat_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.mean_deriv
#print axioms XuGap.MagneticGrid.WilsonPatch.mean_nonneg
#print axioms XuGap.MagneticGrid.WilsonPatch.mean_zero
#print axioms XuGap.MagneticGrid.WilsonPatch.scalar_le
#print axioms XuGap.MagneticGrid.WilsonPatch.heat_le
#print axioms XuGap.MagneticGrid.WilsonPatch.plane_heat

end XuGap.MagneticGrid.WilsonPatch
