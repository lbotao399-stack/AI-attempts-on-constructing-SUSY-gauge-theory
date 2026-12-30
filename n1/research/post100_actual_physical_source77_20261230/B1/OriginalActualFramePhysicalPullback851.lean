import OriginalActualFrameMinimizerImplicit851
import OriginalActualNativeOrderedPathAnalyticJet851
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option maxRecDepth 8000
set_option maxHeartbeats 700000
namespace XuGap.ActualFramePhysicalPullback851
open ActualFiniteSU2OverlapU01 ActualFrameAnalyticObjective851 ActualFrameImplicit851
  ActualFrameMinimizerImplicit851 ActualNativeOrderedPathAnalyticJet851
  ActualNativeSignedRootedPredictor851
open scoped Matrix Topology ContDiff
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra
variable {n:ℕ} [NeZero n] {S A P:Type} [Fintype A] [Fintype P] [DecidableEq A]

/-- The actual pair coefficient is the genuine preliminary path,
literal pair path, and inverse other preliminary path. The chart
variation is the physical real left native link exponential. -/
def pairW (U:Config n) (D:Link n→Mat2) (site preRoot:S→Site n)
    (pre:S→List Step) (l r:P→S) (path:P→List Step) (t:ℝ) : P→Mat2 :=
  fun p=>pathCurve U D (preRoot (l p)) (pre (l p)) t *
    pathCurve U D (site (l p)) (path p) t *
    star (pathCurve U D (preRoot (r p)) (pre (r p)) t)

def pairWdot (U:Config n) (D:Link n→Mat2) (site preRoot:S→Site n)
    (pre:S→List Step) (l r:P→S) (path:P→List Step) : P→Mat2 :=
  fun p=>
    (pathTangent U D (preRoot (l p)) (pre (l p)) *
      pathBase U (site (l p)) (path p) +
     pathBase U (preRoot (l p)) (pre (l p)) *
      pathTangent U D (site (l p)) (path p)) *
       star (pathBase U (preRoot (r p)) (pre (r p))) +
     (pathBase U (preRoot (l p)) (pre (l p)) *
      pathBase U (site (l p)) (path p)) *
       star (pathTangent U D (preRoot (r p)) (pre (r p)))

theorem pairW_hasDerivAt (U:Config n) (D:Link n→Mat2) (site preRoot:S→Site n)
    (pre:S→List Step) (l r:P→S) (path:P→List Step) :
    HasDerivAt (pairW U D site preRoot pre l r path) (pairWdot U D site preRoot pre l r path) (0:ℝ) := by
  apply hasDerivAt_pi.mpr
  intro p
  have h := ((pathCurve_hasDerivAt U D (preRoot (l p)) (pre (l p))).mul
    (pathCurve_hasDerivAt U D (site (l p)) (path p))).mul
    (pathCurve_hasDerivAt U D (preRoot (r p)) (pre (r p))).star
  simpa [pairW,pairWdot,pathCurve_zero] using h

/-- Actual local solution of the true force now pulled back to one
physical link-direction curve, with true ordered W tangent. No
independent differentiable predictor derivative is given. -/
theorem physicalFrameTangent (B:S→A→Fin 3→ℝ)
    (U:Config n) (D:Link n→Mat2) (site preRoot:S→Site n)
    (pre:S→List Step) (l r:P→S) (path:P→List Step) (w:P→ℝ)
    (z0:A→ℝ)
    (h:IsUnit (actualHess B l r w (z0,pairW U D site preRoot pre l r path 0)))
    (hz:frameForce B l r w (z0,pairW U D site preRoot pre l r path 0)=0) :
    ∃ z:ℝ→A→ℝ,z 0=z0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ),frameForce B l r w (z t,pairW U D site preRoot pre l r path t)=0) ∧
      HasDerivAt z
        (-(Ring.inverse (actualHess B l r w (z0,pairW U D site preRoot pre l r path 0))
          (actualMixed B l r w (z0,pairW U D site preRoot pre l r path 0)
            (pairWdot U D site preRoot pre l r path)))) 0 := by
  obtain ⟨f,hf0,hf,hdf⟩:=actualFrameStationary B l r w
    (z0,pairW U D site preRoot pre l r path 0) h hz
  let z:=f ∘ pairW U D site preRoot pre l r path
  have hW:=pairW_hasDerivAt U D site preRoot pre l r path
  refine ⟨z,hf0,?_,?_⟩
  · exact hW.continuousAt.tendsto.eventually hf
  · simpa [z] using hdf.hasFDerivAt.comp_hasDerivAt 0 hW

end
end XuGap.ActualFramePhysicalPullback851
#print axioms XuGap.ActualFramePhysicalPullback851.pairW_hasDerivAt
#print axioms XuGap.ActualFramePhysicalPullback851.physicalFrameTangent
