import TargetLocalWard.Domination
import TargetLocalWard.LiftCriterion
import TargetLocalWard.Independence

/-! Testing only one scalar after the actual linear response suffices to bound every compatible Hessian, even on a wrapping patch. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
open scoped Classical
variable {P : Set (Edge N)}
theorem pulled_bound {ρ : Chart N} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : GaugeField N → Y} (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] Frame N) :
    ‖hess (readField ρ f ∘ T)‖ ≤ ‖hess (readField ρ f)‖ *
      ‖hess (readField (ordered N) (detector P) ∘ T)‖ := by
  let B := hess (readField (ordered N) (detector P) ∘ T)
  let H := hess (readField ρ f)
  have d : ContDiffAt ℝ 2 (readField (ordered N) (detector P)) 0 :=
    ((detects_smooth P).of_le (by norm_num)).contDiffAt
  have e (x : E) : Real.sqrt (hess (readField (ordered N) (detector P)) (T x) (T x)) ≤
      Real.sqrt ‖B‖ * ‖x‖ := by
    rw [← hess_pull T d]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (norm_nonneg B),sq,← mul_assoc]
    refine (le_abs_self (B x x)).trans ?_
    rw [← Real.norm_eq_abs]
    exact ((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg x))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg H) (norm_nonneg B))
    fun x => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [hess_pull T hd]
  refine (dominated h hd (T x) (T y)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (e x) (norm_nonneg H)) (e y)
    (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  change ‖H‖ * (Real.sqrt ‖B‖ * ‖x‖) * (Real.sqrt ‖B‖ * ‖y‖) = ‖H‖ * ‖B‖ * ‖x‖ * ‖y‖
  linear_combination ‖H‖ * ‖x‖ * ‖y‖ * Real.sq_sqrt (norm_nonneg B)

end
end TargetLocalWard

#print axioms TargetLocalWard.pulled_bound
