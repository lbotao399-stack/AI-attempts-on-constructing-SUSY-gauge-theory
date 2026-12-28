import XuGap.NativeGWGammaScalarReality947
import XuGap.ActualNativeQuaternionicMatrix
namespace XuGap.NativeGWActualGammaReality947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator

theorem actualGamma_jReal (n:ℕ) [NeZero n]:jReal (jMatrix n) (gammaMatrix n):=by
  unfold jReal
  ext i j
  unfold gammaMatrix
  rw [Matrix.diagonal_mul]
  rw [show (Matrix.diagonal (fun a:FullIndex n=>gammaSign a.2.2)).map star=
    Matrix.diagonal (fun a:FullIndex n=>star (gammaSign a.2.2)) by
      ext a b;by_cases h:a=b <;> simp [Matrix.diagonal_apply,h]]
  rw [Matrix.mul_diagonal,gammaSign_star]
  by_cases h:jRev i=j
  · subst j
    change gammaSign i.2.2*(if jRev i=jRev i then jSign i else 0)=
      (if jRev i=jRev i then jSign i else 0)*gammaSign (Fin.rev i.2.2)
    rw [gammaSign_rev,mul_comm]
  · simp [jMatrix,h]


end
end XuGap.NativeGWActualGammaReality947
#print axioms XuGap.NativeGWActualGammaReality947.actualGamma_jReal
