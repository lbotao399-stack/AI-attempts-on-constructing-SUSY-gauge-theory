import OriginalActualFrameAnalyticObjective851
import OriginalActualFramePairAnalyticHessian851
import OriginalActualFrameFlatHessian851
import OriginalActualFrameImplicit851
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
namespace XuGap.ActualFrameFlatAnalyticBind851
open ActualFiniteSU2OverlapU01 ActualFrameAnalyticObjective851
  ActualFramePairAnalyticHessian851 ActualNativeGaugeLogJet851
  ActualFrameImplicit851 ActualFrameFlatHessian851
open scoped Matrix BigOperators ContDiff
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra
variable {S A P : Type} [Fintype A] [Fintype P]

def coordValue (B:S→A→Fin 3→ℝ) (x:S) (z:A→ℝ) (c:Fin 3) : ℝ :=
  ∑ a,z a*B x a c

theorem chartVector_lie (B:S→A→Fin 3→ℝ) (x:S) (z:A→ℝ) :
    chartVector B x z=lie (coordValue B x z) := by
  unfold chartVector chartLie lie coordValue
  simp only [Finset.smul_sum,smul_smul,Finset.sum_smul]
  exact Finset.sum_comm

theorem chartVector_scale (B:S→A→Fin 3→ℝ) (x:S) (z:A→ℝ) (t:ℝ) :
    chartVector B x (t•z)=t•chartVector B x z := by
  simp [chartVector,Pi.smul_apply,smul_smul,Finset.smul_sum]

/-- The actual native chart on a flat pair data set (W = I) is
exactly the original real compact pair curves, not a replacement
quadratic action. -/
theorem flatCurve_eq (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ) (z:A→ℝ) (t:ℝ) :
    frameObjective B l r w (t•z,fun _=>1) =
      ∑ p,w p*pairCurve (coordValue B (l p) z) (coordValue B (r p) z) t := by
  unfold frameObjective pairCurve gaugeWord expAlong
  simp only [chartVector_scale]
  simp only [chartVector_lie,smul_zero,NormedSpace.exp_zero,mul_one]
  simp [realTraceCLM_apply,smul_neg]

/-- Genuine actual flat second direction from the literal finite
compact objective and true native matrix exponential derivative. -/
theorem flatCurve_second (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ) (z:A→ℝ) :
    HasDerivAt (fun t:ℝ=>deriv (fun t:ℝ=>frameObjective B l r w (t•z,fun _=>1)) t)
      (∑ p,w p*∑ c,(coordValue B (l p) z c-coordValue B (r p) z c)^2) 0 := by
  simp_rw [flatCurve_eq]
  have hd:∀ t:ℝ,deriv (fun t:ℝ=>∑ p,w p*pairCurve (coordValue B (l p) z) (coordValue B (r p) z) t) t =
      ∑ p,w p*deriv (pairCurve (coordValue B (l p) z) (coordValue B (r p) z)) t := by
    intro t
    have h:∀ p:P,HasDerivAt (pairCurve (coordValue B (l p) z) (coordValue B (r p) z))
      (deriv (pairCurve (coordValue B (l p) z) (coordValue B (r p) z)) t) t := by
      intro p
      rw [pairCurve_deriv]
      have hg:=trCLM.hasFDerivAt.comp_hasDerivAt t
        (gaugeWord_hasDerivAt (lie (coordValue B (l p) z)) 0 (-lie (coordValue B (r p) z)) t)
      simpa [pairCurve,Function.comp_def,zero_sub,trCLM_eq,neg_div] using
        ((hasDerivAt_const t (1:ℝ)).sub (hg.div_const 2))
    exact (HasDerivAt.sum (fun p _=>(h p).const_mul (w p))).deriv
  simp_rw [hd]
  exact HasDerivAt.sum (fun p _=>(pairCurve_second (coordValue B (l p) z) (coordValue B (r p) z)).const_mul (w p))

/-- Derivative of the actual force's parent objective evaluated on
the held-input native line. This gives its *actual* second FDeriv
diagonal (not an independently supplied Hessian). -/
theorem flatCurve_fderiv_second
    (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ) (z:A→ℝ) :
    fderiv ℝ (fderiv ℝ (frameObjective B l r w)) ((0:A→ℝ),fun _=>1)
      (z,0) (z,0) =
      ∑ p,w p*∑ c,(coordValue B (l p) z c-coordValue B (r p) z c)^2 := by
  let p0:Arg A P:=(0,fun _=>1)
  let v:Arg A P:=(z,0)
  have hline:∀ t:ℝ,HasDerivAt (fun t:ℝ=>p0+t•v) v t := by
    intro t
    simpa using (hasDerivAt_const t p0).add ((hasDerivAt_id t).smul_const v)
  have hlineeq:∀ t:ℝ,p0+t•v=(t•z,fun _=>1) := by intro t; simp [p0,v]
  have hd:∀ t:ℝ,deriv (fun t:ℝ=>frameObjective B l r w (p0+t•v)) t =
      fderiv ℝ (frameObjective B l r w) (p0+t•v) v := by
    intro t
    exact (((frameObjective_smooth B l r w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hline t)).deriv
  have h2 : HasFDerivAt (fderiv ℝ (frameObjective B l r w))
      (fderiv ℝ (fderiv ℝ (frameObjective B l r w)) p0) (p0+(0:ℝ)•v) := by
    simpa using (((frameObjective_smooth B l r w).fderiv_right (m:=∞) (by simp)).differentiable (by simp) p0).hasFDerivAt
  have hh : HasDerivAt (fun t:ℝ=>fderiv ℝ (frameObjective B l r w) (p0+t•v))
      (fderiv ℝ (fderiv ℝ (frameObjective B l r w)) p0 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (F:=Arg A P) (E:=Arg A P→L[ℝ]ℝ)
      (f:=fun t:ℝ=>p0+t•v) (f':=v) (l:=fderiv ℝ (frameObjective B l r w))
      (l':=fderiv ℝ (fderiv ℝ (frameObjective B l r w)) p0) (0:ℝ) h2 (hline 0)
  have hhe : HasDerivAt (fun t:ℝ=>fderiv ℝ (frameObjective B l r w) (p0+t•v) v)
      (fderiv ℝ (fderiv ℝ (frameObjective B l r w)) p0 v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0:ℝ) hh
  have hactual:=flatCurve_second B l r w z
  simp_rw [←hlineeq,hd] at hactual
  exact hhe.unique hactual

end
end XuGap.ActualFrameFlatAnalyticBind851
#print axioms XuGap.ActualFrameFlatAnalyticBind851.chartVector_lie
#print axioms XuGap.ActualFrameFlatAnalyticBind851.flatCurve_eq
#print axioms XuGap.ActualFrameFlatAnalyticBind851.flatCurve_second
#print axioms XuGap.ActualFrameFlatAnalyticBind851.flatCurve_fderiv_second
