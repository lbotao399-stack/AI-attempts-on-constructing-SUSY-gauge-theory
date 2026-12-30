import OriginalActualFramePhysicalPair851
import Mathlib.Tactic

/-! Exact first and all four ordered second derivatives of the
literal transported unit-quaternion pair cost. The independent
two endpoint coordinates are kept until the global patch sum. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualFrameSqrtChart851
open scoped Matrix BigOperators
noncomputable section

def pairBilinear (W:SU2)(a b:Fin 4→ℝ):ℝ:=
  ∑ i:Fin 4,∑ j:Fin 4,rightQuaternionMatrix W i j*a j*b i

theorem pairBilinearLeftD (W:SU2)(a:ℝ→Fin 4→ℝ)(da b:Fin 4→ℝ)
    (h:∀i,HasDerivAt (fun t=>a t i) (da i) 0):
    HasDerivAt (fun t=>pairBilinear W (a t) b) (pairBilinear W da b) 0:=by
  unfold pairBilinear
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact ((h j).const_mul (rightQuaternionMatrix W i j)).mul_const (b i)

theorem pairBilinearRightD (W:SU2)(a:Fin 4→ℝ)(b:ℝ→Fin 4→ℝ)(db:Fin 4→ℝ)
    (h:∀i,HasDerivAt (fun t=>b t i) (db i) 0):
    HasDerivAt (fun t=>pairBilinear W a (b t)) (pairBilinear W a db) 0:=by
  unfold pairBilinear
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (h i).const_mul (rightQuaternionMatrix W i j*a j)

def pairGradLeft (W:SU2)(z w:ZVec)(j:Fin 3):ℝ:=
  -pairBilinear W (chartD z j) (chartRead w)

def pairGradRight (W:SU2)(z w:ZVec)(j:Fin 3):ℝ:=
  -pairBilinear W (chartRead z) (chartD w j)

def pairHessianLL (W:SU2)(z w:ZVec)(j k:Fin 3):ℝ:=
  -pairBilinear W (chartDD z j k) (chartRead w)

def pairHessianLR (W:SU2)(z w:ZVec)(j k:Fin 3):ℝ:=
  -pairBilinear W (chartD z j) (chartD w k)

def pairHessianRR (W:SU2)(z w:ZVec)(j k:Fin 3):ℝ:=
  -pairBilinear W (chartRead z) (chartDD w j k)

theorem actualPairGradL (W:SU2)(z w:ZVec)(j:Fin 3)(h:squareSum z<1):
    HasDerivAt (fun t=>physicalPair W (coordShift z j t) w) (pairGradLeft W z w j) 0:=by
  have hD:=pairBilinearLeftD W (fun t=>chartRead (coordShift z j t)) (chartD z j) (chartRead w)
      (fun i=>chartReadDerivative z j h i)
  exact hD.const_sub 1

theorem actualPairGradR (W:SU2)(z w:ZVec)(j:Fin 3)(h:squareSum w<1):
    HasDerivAt (fun t=>physicalPair W z (coordShift w j t)) (pairGradRight W z w j) 0:=by
  have hD:=pairBilinearRightD W (chartRead z) (fun t=>chartRead (coordShift w j t)) (chartD w j)
      (fun i=>chartReadDerivative w j h i)
  exact hD.const_sub 1

theorem actualPairHessianLL (W:SU2)(z w:ZVec)(j k:Fin 3)(h:squareSum z<1):
    HasDerivAt (fun t=>pairGradLeft W (coordShift z k t) w j) (pairHessianLL W z w j k) 0:=by
  have hd:=pairBilinearLeftD W (fun t=>chartD (coordShift z k t) j) (chartDD z j k) (chartRead w)
      (fun i=>chartDSecondDerivative z j k h i)
  exact hd.neg

theorem actualPairHessianLR (W:SU2)(z w:ZVec)(j k:Fin 3)(h:squareSum w<1):
    HasDerivAt (fun t=>pairGradLeft W z (coordShift w k t) j) (pairHessianLR W z w j k) 0:=by
  have hd:=pairBilinearRightD W (chartD z j) (fun t=>chartRead (coordShift w k t)) (chartD w k)
      (fun i=>chartReadDerivative w k h i)
  exact hd.neg

theorem actualPairHessianRL (W:SU2)(z w:ZVec)(j k:Fin 3)(h:squareSum z<1):
    HasDerivAt (fun t=>pairGradRight W (coordShift z k t) w j) (pairHessianLR W z w k j) 0:=by
  have hd:=pairBilinearLeftD W (fun t=>chartRead (coordShift z k t)) (chartD z k) (chartD w j)
      (fun i=>chartReadDerivative z k h i)
  exact hd.neg

theorem actualPairHessianRR (W:SU2)(z w:ZVec)(j k:Fin 3)(h:squareSum w<1):
    HasDerivAt (fun t=>pairGradRight W z (coordShift w k t) j) (pairHessianRR W z w j k) 0:=by
  have hd:=pairBilinearRightD W (chartRead z) (fun t=>chartD (coordShift w k t) j) (chartDD w j k)
      (fun i=>chartDSecondDerivative w j k h i)
  exact hd.neg

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.actualPairGradL
#print axioms XuGap.ActualFramePhysicalPair851.actualPairGradR
#print axioms XuGap.ActualFramePhysicalPair851.actualPairHessianLL
#print axioms XuGap.ActualFramePhysicalPair851.actualPairHessianLR
#print axioms XuGap.ActualFramePhysicalPair851.actualPairHessianRL
#print axioms XuGap.ActualFramePhysicalPair851.actualPairHessianRR
