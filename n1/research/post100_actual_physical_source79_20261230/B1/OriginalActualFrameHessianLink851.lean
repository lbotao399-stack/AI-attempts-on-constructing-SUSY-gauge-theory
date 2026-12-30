import OriginalActualFrameFlatAnalyticBind851
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
namespace XuGap.ActualFrameHessianLink851
open ActualFiniteSU2OverlapU01 ActualFrameAnalyticObjective851 ActualFrameImplicit851
  ActualFrameFlatAnalyticBind851 ActualFrameFlatHessian851
open scoped Matrix BigOperators ContDiff ENat
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra
variable {S A P:Type} [Fintype A] [Fintype P] [DecidableEq A]

/-- The native force-coordinate Hessian is the true second derivative
of the same objective, evaluated in the actual single coordinate
direction, not a new matrix. -/
theorem actualHess_eval (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) (z:A→ℝ) (a:A) :
    actualHess B l r w p z a =
      fderiv ℝ (fderiv ℝ (frameObjective B l r w)) p (z,0) (Pi.single a 1,0) := by
  have hobj:ContDiff ℝ ∞ (fderiv ℝ (frameObjective B l r w)):=
    (frameObjective_smooth B l r w).fderiv_right (by simp)
  have hrow:∀ a:A,DifferentiableAt ℝ
      (fun p:Arg A P=>fderiv ℝ (frameObjective B l r w) p (Pi.single a 1,0)) p := by
    intro a
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1,(0:P→Mat2))).differentiableAt.comp p
      (hobj.differentiable (by simp) p))
  unfold actualHess frameForce
  rw [fderiv_pi hrow]
  change fderiv ℝ (fun p:Arg A P=>fderiv ℝ (frameObjective B l r w) p (Pi.single a 1,0)) p (z,0)=_
  rw [fderiv_clm_apply (hobj.differentiable (by simp) p) (differentiableAt_const (Pi.single a 1,(0:P→Mat2)))]
  simp

omit [DecidableEq A] in
theorem coordValue_add (B:S→A→Fin 3→ℝ) (x:S) (u v:A→ℝ) (c:Fin 3) :
    coordValue B x (u+v) c = coordValue B x u c+coordValue B x v c := by
  simp [coordValue,Pi.add_apply,add_mul,Finset.sum_add_distrib]

omit [DecidableEq A] in
/-- Polarization of the ACTUAL smooth original flat objective, using
the exact directional second derivative and symmetry of its true
second FDeriv. -/
theorem flatFderiv_bilinear (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ) (u v:A→ℝ) :
    fderiv ℝ (fderiv ℝ (frameObjective B l r w)) ((0:A→ℝ),fun _=>1)
      (u,0) (v,0) =
      ∑ p,w p*∑ c,(coordValue B (l p) u c-coordValue B (r p) u c)*
        (coordValue B (l p) v c-coordValue B (r p) v c) := by
  let H:=fderiv ℝ (fderiv ℝ (frameObjective B l r w)) ((0:A→ℝ),fun _=>1)
  have hsym := ((frameObjective_smooth B l r w).contDiffAt (x:=(((0:A→ℝ),fun _=>1) : Arg A P))).isSymmSndFDerivAt (by simp; change ((↑(2:ℕ∞)):WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)); exact WithTop.coe_le_coe.mpr le_top)
  have hs : H (u,0) (v,0)=H (v,0) (u,0):=hsym.eq _ _
  have h1:=flatCurve_fderiv_second B l r w u
  have h2:=flatCurve_fderiv_second B l r w v
  have h3:=flatCurve_fderiv_second B l r w (u+v)
  change H (u,0) (u,0)=_ at h1
  change H (v,0) (v,0)=_ at h2
  change H (u+v,0) (u+v,0)=_ at h3
  have hp : ((u+v,0):Arg A P)=(u,0)+(v,0):=by simp
  rw [hp] at h3
  simp only [map_add,ContinuousLinearMap.add_apply] at h3
  rw [hs,h1,h2] at h3
  simp only [coordValue_add] at h3
  have he:(∑ p,w p*∑ c,(coordValue B (l p) u c+coordValue B (l p) v c-
      (coordValue B (r p) u c+coordValue B (r p) v c))^2) =
      (∑ p,w p*∑ c,(coordValue B (l p) u c-coordValue B (r p) u c)^2)+
      (∑ p,w p*∑ c,(coordValue B (l p) v c-coordValue B (r p) v c)^2)+
      2*(∑ p,w p*∑ c,(coordValue B (l p) u c-coordValue B (r p) u c)*
        (coordValue B (l p) v c-coordValue B (r p) v c)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [he] at h3
  linarith

end
end XuGap.ActualFrameHessianLink851
#print axioms XuGap.ActualFrameHessianLink851.actualHess_eval
#print axioms XuGap.ActualFrameHessianLink851.flatFderiv_bilinear
