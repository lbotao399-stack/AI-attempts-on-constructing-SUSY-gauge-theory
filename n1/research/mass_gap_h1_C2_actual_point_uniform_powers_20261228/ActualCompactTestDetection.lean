import XuGap.ActualTestShift
import XuGap.OffsetTransfer
import Mathlib.Analysis.Calculus.BumpFunction.Normed
noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped SchwartzMap
namespace XuGap
theorem actualCompactTest_detect (G:Momentum→ℂ) (hG:Continuous G)
    (h:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∫ y,f y*G y=0) (x:Momentum):G x=0:=by
  by_contra hn
  have hε:0<‖G x‖:=norm_pos_iff.mpr hn
  obtain ⟨δ,hδ,hclose⟩:=Metric.continuousAt_iff.mp (hG.continuousAt (x:=x)) (‖G x‖/2) (half_pos hε)
  let b:ContDiffBump x:=⟨δ/4,δ/2,by positivity,by linarith⟩
  let f:SpaceTest:=compactSchwartz (f:=fun y=>(b.normed volume y:ℂ))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (n:=⊤)))
    (b.hasCompactSupport_normed.comp_left (g:=Complex.ofReal) (by simp))
  have hf:HasCompactSupport (⇑f:Momentum→ℂ):=b.hasCompactSupport_normed.comp_left (g:=Complex.ofReal) (by simp)
  have hz:=h f hf
  change (∫ y,(b.normed volume y:ℂ)*G y)=0 at hz
  have hi:Integrable (fun y=>b.normed volume y • G y):=
    (b.continuous_normed.smul hG).integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
  have he:(∫ y,b.normed volume y • (G y-G x))= -G x:=by
    simp_rw [smul_sub]
    rw [integral_sub hi (b.integrable_normed.smul_const _),b.integral_normed_smul]
    simp_rw [←Complex.real_smul] at hz
    rw [hz,zero_sub]
  have hBound:‖∫ y,b.normed volume y • (G y-G x)‖≤‖G x‖/2:=by
    have hv:(∫ y,b.normed volume y*(‖G x‖/2))=‖G x‖/2:=by rw [integral_mul_const,b.integral_normed,one_mul]
    refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const _) ?_).trans_eq hv
    filter_upwards with y
    by_cases hb:b.normed volume y=0
    · simp [hb]
    have hy:y∈Function.support (b.normed volume):=hb
    rw [b.support_normed_eq,mem_ball] at hy
    rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left ((hclose (hy.trans (by change δ/2<δ;linarith))).le) (b.nonneg_normed _)
  rw [he,norm_neg] at hBound
  linarith
#print axioms XuGap.actualCompactTest_detect
end XuGap
