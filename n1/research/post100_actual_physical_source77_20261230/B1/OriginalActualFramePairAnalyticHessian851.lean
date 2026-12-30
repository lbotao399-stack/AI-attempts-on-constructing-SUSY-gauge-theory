import OriginalActualNativeGaugeLogJet851
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option maxRecDepth 8000
set_option maxHeartbeats 700000
namespace XuGap.ActualFramePairAnalyticHessian851
open ActualFiniteSU2OverlapU01 ActualNativeGaugeLogJet851
open scoped Matrix BigOperators
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra

/-- Actual native real Lie element, with literal three i-Pauli coordinates. -/
def lie (a:Fin 3→ℝ) : Mat2 := ∑ c,a c • colorBasis c

theorem lie_trace (a b:Fin 3→ℝ) :
    traceReal (lie a*lie b)= -2*(∑ c,a c*b c) := by
  simp [lie,Fin.sum_univ_three,colorBasis,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,traceReal,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply,
    Complex.add_re,Complex.mul_re,Complex.smul_re,Complex.smul_im]
  ring

/-- Actual real pair action along the real exponential chart at flat
W=1, with original cost normalization and signed difference. -/
def pairCurve (a b:Fin 3→ℝ) (t:ℝ) : ℝ :=
  1-traceReal (gaugeWord (lie a) 0 (-lie b) t)/2

def trCLM : Mat2→L[ℝ]ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (n:=Fin 2) (α:=ℝ) (R:=ℂ)).toContinuousLinearMap

theorem trCLM_eq (M:Mat2) : trCLM M=traceReal M:=rfl

theorem pairCurve_deriv (a b:Fin 3→ℝ) (t:ℝ) :
    deriv (pairCurve a b) t = -trCLM (gaugeWordD (lie a) 0 (-lie b) t)/2 := by
  have h:=trCLM.hasFDerivAt.comp_hasDerivAt t (gaugeWord_hasDerivAt (lie a) 0 (-lie b) t)
  have h2:= (hasDerivAt_const t (1:ℝ)).sub (h.div_const 2)
  convert h2.deriv using 1
  ring

/-- True second derivative of the compact real actual pair profile.
The exact finite real matrix derivative and actual Pauli trace give
the physical ordered difference-square coefficient, not a postulated
quadratic Hessian. -/
theorem pairCurve_second (a b:Fin 3→ℝ) :
    HasDerivAt (fun t:ℝ=>deriv (pairCurve a b) t)
      (∑ c,(a c-b c)^2) 0 := by
  simp_rw [pairCurve_deriv]
  have h0 := gaugeWord_second (lie a) 0 (-lie b)
  simp_rw [gaugeWord_deriv] at h0
  have h := (trCLM.hasFDerivAt.comp_hasDerivAt 0 h0).neg.div_const 2
  convert h using 1
  · simp only [zero_mul,mul_zero,add_zero,zero_add,neg_mul,mul_neg,neg_neg,map_add,map_neg]
    simp only [trCLM_eq,lie_trace,Fin.sum_univ_three]
    simp [traceReal]
    ring

end
end XuGap.ActualFramePairAnalyticHessian851
#print axioms XuGap.ActualFramePairAnalyticHessian851.lie_trace
#print axioms XuGap.ActualFramePairAnalyticHessian851.pairCurve_deriv
#print axioms XuGap.ActualFramePairAnalyticHessian851.pairCurve_second
