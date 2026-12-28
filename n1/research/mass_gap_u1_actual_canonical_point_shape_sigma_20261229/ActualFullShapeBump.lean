import XuGap.ActualCompactTestDetection
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap
namespace XuGap
variable (r:ℝ) (hr:0<r)
def actualFullShapeBump:ContDiffBump (0:Momentum):=⟨r/2,r,by positivity,by linarith⟩
def actualFullShapeTest:SpaceTest:=compactSchwartz
    (f:=fun y:Momentum=>((actualFullShapeBump r hr).normed volume y:ℂ))
    (Complex.ofRealCLM.contDiff.comp ((actualFullShapeBump r hr).contDiff_normed (n:=⊤)))
    ((actualFullShapeBump r hr).hasCompactSupport_normed.comp_left (g:=Complex.ofReal) (by simp))
theorem actualFullShapeTest_apply (x:Momentum):
    actualFullShapeTest r hr x=((actualFullShapeBump r hr).normed volume x:ℂ):=rfl
theorem actualFullShapeTest_compact:HasCompactSupport (⇑(actualFullShapeTest r hr):Momentum→ℂ):=
  (actualFullShapeBump r hr).hasCompactSupport_normed.comp_left (g:=Complex.ofReal) (by simp)
theorem actualFullShapeTest_support:tsupport (actualFullShapeTest r hr)⊆closedBall 0 r:=by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have h:((actualFullShapeBump r hr).normed volume x:ℂ)≠0:=hx
  have hx':x∈Function.support ((actualFullShapeBump r hr).normed volume):=by
    intro hz;apply h; exact_mod_cast hz
  rw [(actualFullShapeBump r hr).support_normed_eq] at hx'
  exact ball_subset_closedBall hx'
theorem actualFullShapeTest_mass:∫ x,actualFullShapeTest r hr x=1:=by
  simp_rw [actualFullShapeTest_apply]
  rw [integral_complex_ofReal,(actualFullShapeBump r hr).integral_normed]
  norm_num
theorem actualFullShapeTest_L1:∫ x,‖actualFullShapeTest r hr x‖=1:=by
  simp_rw [actualFullShapeTest_apply,Complex.norm_real,Real.norm_of_nonneg ((actualFullShapeBump r hr).nonneg_normed _)]
  exact (actualFullShapeBump r hr).integral_normed
#print axioms XuGap.actualFullShapeTest_apply
#print axioms XuGap.actualFullShapeTest_compact
#print axioms XuGap.actualFullShapeTest_support
#print axioms XuGap.actualFullShapeTest_mass
#print axioms XuGap.actualFullShapeTest_L1
end XuGap
