import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! The target reconstruction uses actual Schwartz tests on Euclidean
four-space. The half-site translation discrepancy is an exact
one-spacing O(a) coefficient bound, with fixed seminorm; this alone
is not an interacting smeared marked expectation bound. -/
namespace Paper
open scoped SchwartzMap NNReal
noncomputable section
set_option maxHeartbeats 300000
abbrev ActualPortStep05Space432:=EuclideanSpace ℝ (Fin 4)

theorem actualPortStep05SchwartzLip432 (f:𝓢(ActualPortStep05Space432,ℂ)):
    ∃ C:ℝ≥0,LipschitzWith C f:=by
  let C:ℝ≥0:=⟨SchwartzMap.seminorm ℝ 0 1 f,le_trans (by positivity) (f.le_seminorm ℝ 0 1 0)⟩
  refine ⟨C,lipschitzWith_of_nnnorm_fderiv_le f.differentiable ?_⟩
  intro x
  change ‖fderiv ℝ f x‖≤SchwartzMap.seminorm ℝ 0 1 f
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using f.le_seminorm ℝ 0 1 x

theorem actualPortStep05SchwartzPlaneShift432 (f:𝓢(ActualPortStep05Space432,ℂ)):
    ∃ C:ℝ≥0,∀ a:ℝ,∀ x:ActualPortStep05Space432,
      ‖f (x-a • EuclideanSpace.single (3:Fin 4) 1)-f x‖≤C*|a|:=by
  obtain ⟨C,hC⟩:=actualPortStep05SchwartzLip432 f
  refine ⟨C,?_⟩
  intro a x
  have h:=hC.dist_le_mul (x-a • EuclideanSpace.single (3:Fin 4) 1) x
  rw [dist_eq_norm,dist_eq_norm] at h
  have he:(x-a • EuclideanSpace.single (3:Fin 4) (1:ℝ))-x=-(a • EuclideanSpace.single (3:Fin 4) (1:ℝ)):=by abel
  rw [he,norm_neg,norm_smul,EuclideanSpace.norm_single,norm_one,mul_one,Real.norm_eq_abs] at h
  exact h
end
end Paper
#print axioms Paper.actualPortStep05SchwartzLip432
#print axioms Paper.actualPortStep05SchwartzPlaneShift432
