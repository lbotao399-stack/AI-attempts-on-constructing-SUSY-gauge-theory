import XuGap.OriginalU10AdmittedPointBump851
import Mathlib.MeasureTheory.Integral.Pi
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {J:Type} [Fintype J] (p:J→Momentum) (r:ℝ)(hr:0<r)
/-- Literal product of individually normalized compact bumps in the
original word configuration integral, not a renormalized joint fit. -/
def originalU10PointWordWeight851 (x:J→Momentum):ℝ:=
  ∏ j,(originalU10PointBump851 (p j) r hr).normed volume (x j)
theorem originalU10PointWeight_integral851:
    ∫ x,originalU10PointWordWeight851 p r hr x ∂volume=1:=by
  unfold originalU10PointWordWeight851
  rw [integral_fintype_prod_eq_prod]
  simp [ContDiffBump.integral_normed]
theorem originalU10PointWeight_nonneg851 (x:J→Momentum):0≤originalU10PointWordWeight851 p r hr x:=by
  unfold originalU10PointWordWeight851
  exact Finset.prod_nonneg (fun j _=>ContDiffBump.nonneg_normed (originalU10PointBump851 (p j) r hr) (x j))
theorem originalU10PointWeight_support851 (x:J→Momentum)
    (hx:originalU10PointWordWeight851 p r hr x≠0):∀ j,dist (x j) (p j)<r:=by
  intro j
  have hn:(originalU10PointBump851 (p j) r hr).normed volume (x j)≠0:=by
    intro hz;apply hx;exact Finset.prod_eq_zero (Finset.mem_univ j) hz
  have h: x j ∈ Metric.ball (p j) (originalU10PointBump851 (p j) r hr).rOut:=by
    rw [←ContDiffBump.support_normed_eq (μ:=volume)]
    exact hn
  exact h
theorem originalU10PointWeight_integrable851:
    Integrable (originalU10PointWordWeight851 p r hr) volume:=by
  have hc:Continuous (originalU10PointWordWeight851 p r hr):=by
    unfold originalU10PointWordWeight851
    exact continuous_finset_prod _ (fun j _=>(ContDiffBump.continuous_normed _).comp (continuous_apply j))
  let K:=Set.pi Set.univ (fun j=>Metric.closedBall (p j) r)
  have hK:IsCompact K:=by
    have he:K={x:J→Momentum | ∀ j,x j∈Metric.closedBall (p j) r}:=by
      ext x;simp [K,Set.pi]
    rw [he]
    exact isCompact_pi_infinite (fun j=>isCompact_closedBall _ _)
  refine hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed))
  intro x hx
  intro j hj
  exact (originalU10PointWeight_support851 p r hr x hx j).le
#print axioms originalU10PointWeight_integral851
#print axioms originalU10PointWeight_nonneg851
#print axioms originalU10PointWeight_support851
#print axioms originalU10PointWeight_integrable851
end
end XuGap.NativeSchwartz
