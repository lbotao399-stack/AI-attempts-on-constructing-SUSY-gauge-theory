import OriginalActualFrameImplicit851
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
namespace XuGap.ActualFrameMinimizerImplicit851
open ActualFiniteSU2OverlapU01 ActualFrameAnalyticObjective851 ActualFrameImplicit851
open scoped Topology ContDiff Matrix
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra
variable {S A P:Type} [Fintype A] [Fintype P] [DecidableEq A]

def frameAug (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ) (p:Arg A P):Arg A P :=
  (frameForce B l r w p,p.2)

/-- Exact derivative of the physical force plus held input, split
into its actual Hessian and mixed force, not independent matrices. -/
def frameAugD (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) : Arg A P→L[ℝ] Arg A P :=
  (fderiv ℝ (frameForce B l r w) p).prod (ContinuousLinearMap.snd ℝ (X A) (Y P))

theorem frameAugD_apply (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p q:Arg A P) :
    frameAugD B l r w p q =
      (actualHess B l r w p q.1 + actualMixed B l r w p q.2,q.2) := by
  unfold frameAugD actualHess actualMixed
  ext a
  · change (fderiv ℝ (frameForce B l r w) p) q a=
      ((fderiv ℝ (frameForce B l r w) p) (q.1,0)+
        (fderiv ℝ (frameForce B l r w) p) (0,q.2)) a
    rw [←map_add]
    have hq : (q.1,(0:Y P))+((0:X A),q.2)=q := by simp
    rw [hq]
  · rfl

/-- Explicit actual inverse of the triangular derivative. -/
def frameAugInv (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) : Arg A P→L[ℝ] Arg A P :=
  ((Ring.inverse (actualHess B l r w p)).comp
      ((ContinuousLinearMap.fst ℝ (X A) (Y P)) -
        (actualMixed B l r w p).comp (ContinuousLinearMap.snd ℝ (X A) (Y P)))).prod
    (ContinuousLinearMap.snd ℝ (X A) (Y P))

theorem frameAugInv_apply (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p q:Arg A P) :
    frameAugInv B l r w p q =
      (Ring.inverse (actualHess B l r w p) (q.1-actualMixed B l r w p q.2),q.2) := rfl

theorem frameAugInv_left (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p q:Arg A P) (h:IsUnit (actualHess B l r w p)) :
    frameAugInv B l r w p (frameAugD B l r w p q)=q := by
  rw [frameAugD_apply,frameAugInv_apply]
  simp only [add_sub_cancel_right]
  have hh:=congrArg (fun L:X A→L[ℝ] X A=>L q.1)
    (Ring.inverse_mul_cancel (actualHess B l r w p) h)
  exact Prod.ext hh rfl

theorem frameAugInv_right (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p q:Arg A P) (h:IsUnit (actualHess B l r w p)) :
    frameAugD B l r w p (frameAugInv B l r w p q)=q := by
  rw [frameAugD_apply,frameAugInv_apply]
  have hh:=congrArg (fun L:X A→L[ℝ] X A=>L (q.1-actualMixed B l r w p q.2))
    (Ring.mul_inverse_cancel (actualHess B l r w p) h)
  change (actualHess B l r w p
    (Ring.inverse (actualHess B l r w p) (q.1-actualMixed B l r w p q.2))+
    actualMixed B l r w p q.2,q.2)=q
  change actualHess B l r w p
    (Ring.inverse (actualHess B l r w p) (q.1-actualMixed B l r w p q.2))=
    q.1-actualMixed B l r w p q.2 at hh
  rw [hh,sub_add_cancel]
    
def frameAugEquiv (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) (h:IsUnit (actualHess B l r w p)) : Arg A P≃L[ℝ]Arg A P where
  toLinearEquiv:=
    { (frameAugD B l r w p).toLinearMap with
      invFun:=frameAugInv B l r w p
      left_inv:=fun q=>frameAugInv_left B l r w p q h
      right_inv:=fun q=>frameAugInv_right B l r w p q h }
  continuous_toFun:=(frameAugD B l r w p).continuous
  continuous_invFun:=(frameAugInv B l r w p).continuous

theorem frameAug_strict (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) (h:IsUnit (actualHess B l r w p)) :
    HasStrictFDerivAt (frameAug B l r w)
      (frameAugEquiv B l r w p h:Arg A P→L[ℝ]Arg A P) p := by
  exact ((frameForce_smooth B l r w).contDiffAt.hasStrictFDerivAt (by simp)).prodMk
    (ContinuousLinearMap.snd ℝ (X A) (Y P)).hasStrictFDerivAt

/-- Actual local stationary mean-zero frame solution in the actual
pair coefficients. The true force is zero at the genuine protected
center, and the derivative is −J⁻¹ mixed with the held W derivative.
No independent implicit function or fitted derivative is supplied. -/
theorem actualFrameStationary (B:S→A→Fin 3→ℝ) (l r:P→S) (w:P→ℝ)
    (p:Arg A P) (h:IsUnit (actualHess B l r w p))
    (hz:frameForce B l r w p=0) :
    ∃ z:Y P→X A,z p.2=p.1 ∧
      (∀ᶠ W in 𝓝 p.2, frameForce B l r w (z W,W)=0) ∧
      HasStrictFDerivAt z (-(Ring.inverse (actualHess B l r w p)).comp
        (actualMixed B l r w p)) p.2 := by
  let e:=frameAugEquiv B l r w p h
  have hf:HasStrictFDerivAt (frameAug B l r w) (e:Arg A P→L[ℝ]Arg A P) p :=
    frameAug_strict B l r w p h
  have hp:frameAug B l r w p=(0,p.2):=by simp [frameAug,hz]
  let g:=hf.localInverse (frameAug B l r w) e p
  let z:Y P→X A:=fun W=>(g (0,W)).1
  refine ⟨z,?_,?_,?_⟩
  · exact congrArg Prod.fst (hp ▸ hf.localInverse_apply_image)
  · have hg := hf.eventually_right_inverse
    rw [hp] at hg
    have ht:Filter.Tendsto (fun W:Y P=>((0:X A),W)) (𝓝 p.2) (𝓝 (0,p.2)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    filter_upwards [ht.eventually hg] with W hW
    have hW2:(g (0,W)).2 = W:=congrArg Prod.snd hW
    have hW1:frameForce B l r w (g (0,W))=0:=congrArg Prod.fst hW
    have hpair:(z W,W)=g (0,W):=Prod.ext rfl hW2.symm
    rw [hpair]
    exact hW1
  · have hi:=hf.to_localInverse
    rw [hp] at hi
    have hn := hi.comp p.2 ((ContinuousLinearMap.inr ℝ (X A) (Y P)).hasStrictFDerivAt)
    have hfin := (ContinuousLinearMap.fst ℝ (X A) (Y P)).hasStrictFDerivAt.comp p.2 hn
    convert hfin using 1
    ext v a
    change (-(Ring.inverse (actualHess B l r w p))) (actualMixed B l r w p v) a =
      (frameAugInv B l r w p (0,v)).1 a
    rw [frameAugInv_apply]
    simp

end
end XuGap.ActualFrameMinimizerImplicit851
#print axioms XuGap.ActualFrameMinimizerImplicit851.frameAugD_apply
#print axioms XuGap.ActualFrameMinimizerImplicit851.frameAugInv_left
#print axioms XuGap.ActualFrameMinimizerImplicit851.frameAugInv_right
#print axioms XuGap.ActualFrameMinimizerImplicit851.actualFrameStationary
