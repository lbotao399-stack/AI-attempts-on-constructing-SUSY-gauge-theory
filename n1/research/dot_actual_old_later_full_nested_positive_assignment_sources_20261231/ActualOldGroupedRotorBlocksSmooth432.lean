import ActualOldNativeRotorSmooth432
import ActualOldGroupedCutoffSmoothDerivative432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! Actual original finite H/T/R rotor germs are smooth on all
real τ. Fundamental rotor is literal sin/cos; adjoint color is
the original trace polynomial. Grouped radial HS² uses smooth
real/imag squares, never the nonsmooth bare complex norm at
zero. The finite complete block χ is the genuine original
smooth transition. Native source only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldRotorAdjointEntry_smooth432(U:Config n)(e l:Link n)(a b c:Fin 3):
    ContDiff ℝ ⊤ (fun τ:ℝ=>adjColor (((colorRotation e a).flow.move τ U) l) b c):=by
  have hf:=actualOldRotorFundamental_smooth432 U e l a
  unfold adjColor traceReal Matrix.trace
  fun_prop

theorem actualOldRotorShift_smooth432(U:Config n)(e:Link n)(a:Fin 3)(μ:Fin 4):
    ContDiff ℝ ⊤ (fun τ:ℝ=>shift ((colorRotation e a).flow.move τ U) μ):=by
  apply contDiff_matrix
  intro i j
  unfold shift
  split
  · have h:=actualOldRotorAdjointEntry_smooth432 U e (i.1,μ) a i.2.2 j.2.2
    fun_prop
  · exact contDiff_const

theorem actualOldRotorWilsonH_smooth432(U:Config n)(e:Link n)(a:Fin 3):
    ContDiff ℝ ⊤ (fun τ:ℝ=>wilsonH ((colorRotation e a).flow.move τ U)):=by
  have hf:=actualOldRotorShift_smooth432 U e a
  unfold wilsonH wilsonX wilsonLap wilsonDiff
  fun_prop

theorem actualOldRotorSlack_smooth432(U:Config n)(e:Link n)(a:Fin 3):
    ContDiff ℝ ⊤ (fun τ:ℝ=>slack (wilsonH ((colorRotation e a).flow.move τ U))):=by
  have hf:=actualOldRotorWilsonH_smooth432 U e a
  unfold slack
  fun_prop

theorem actualOldGroupedRotorH_smooth432(U:Config n)(e:Link n)(a:Fin 3)(x y:Site n):
    ContDiff ℝ ⊤ (actualOldGroupedRotorH432 U e a x y):=by
  have hf:=actualOldRotorWilsonH_smooth432 U e a
  unfold actualOldGroupedRotorH432 actualOldSiteBlock
  apply contDiff_matrix
  intro i j
  exact hf.matrix_apply (x,i) (y,j)

theorem actualOldGroupedRotorR_smooth432(r:ℕ)(U:Config n)(e:Link n)(a:Fin 3)(x y:Site n):
    ContDiff ℝ ⊤ (actualOldGroupedRotorR432 r U e a x y):=by
  have hf:ContDiff ℝ ⊤ (fun τ:ℝ=>(slack (wilsonH ((colorRotation e a).flow.move τ U)))^r):=
    (actualOldRotorSlack_smooth432 U e a).pow r
  unfold actualOldGroupedRotorR432 actualOldSiteBlock
  apply contDiff_matrix
  intro i j
  exact hf.matrix_apply (x,i) (y,j)

theorem actualOldGroupedRotorHSsq_smooth432(B:ℝ→OldColorSpinBlock)
    (hB:ContDiff ℝ ⊤ B):
    ContDiff ℝ ⊤ (fun τ=>actualOldBlockHSsq (B τ)):=by
  unfold actualOldBlockHSsq
  apply contDiff_finset_sum
  intro i _
  apply contDiff_finset_sum
  intro j _
  simp_rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have h:=hB.matrix_apply i j
  fun_prop

theorem actualOldGroupedRotorT_smooth432(k:ℕ)(U:Config n)(e:Link n)(a:Fin 3)(x y:Site n):
    ContDiff ℝ ⊤ (actualOldGroupedRotorT432 k U e a x y):=by
  have hB:=actualOldGroupedRotorR_smooth432 k U e a x y
  have hs:=actualOldGroupedRotorHSsq_smooth432 (actualOldGroupedRotorR432 k U e a x y) hB
  have hc:ContDiff ℝ ⊤ (fun τ=>actualOldGroupedCutoff k
      (actualOldBlockHSsq (actualOldGroupedRotorR432 k U e a x y τ))) :=
    (actualOldGroupedCutoff_contDiff432 k).comp hs
  unfold actualOldGroupedRotorT432 actualOldGroupedTBlock
  change ContDiff ℝ ⊤ (fun τ=>(actualOldGroupedCutoff k
      (actualOldBlockHSsq (actualOldGroupedRotorR432 k U e a x y τ)):ℂ) •
      actualOldGroupedRotorR432 k U e a x y τ)
  fun_prop

end
end XuGap.ActualMicroscopicRowsU01
