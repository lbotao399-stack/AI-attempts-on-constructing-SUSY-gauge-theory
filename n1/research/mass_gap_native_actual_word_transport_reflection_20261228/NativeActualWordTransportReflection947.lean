import XuGap.NativeReflectedAxisRoster947
import XuGap.NativeActualReflectedBackLink947
import XuGap.NativeDonorColorEntries947
import XuGap.ActualNativePhysicalSignPath
namespace XuGap.NativeActualWordTransportReflection947
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualMagneticSignedPaths XuGap.NativeReflectedPath947
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedAxisRoster947
open XuGap.NativeReflectedBandVector947 XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualReflectedBackLink947 XuGap.NativeReflectedPeriodizedEdge947
open XuGap.NativeDonorColorEntries947 XuGap.NativePTransitions947

def actualWordEdge (n:ℕ) (eps:ℝ) (base:Vec→U) (x:Grid n) (a:Step):ColorMat:=
  donorEntries (periodizedBackLink n (backLift n eps base) x a)

def actualWordEdgeR (n:ℕ) (eps:ℝ) (base:Vec→U) (x:Grid n) (a:Step):ColorMat:=
  donorEntries (periodizedBackLink n (backLiftR n eps base) x a)

theorem actualWordEdge_reflect (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U) (x:Grid n) (a:Step):
    actualWordEdgeR n eps base x a=actualWordEdge n eps base (rGrid x) (reflStep a):=
  congrArg donorEntries (actual_periodized_back_reflect n eps base x a)

theorem matrixGridPath_reflect (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (x:Grid n) (l:List Step):
    matrixGridPath n (actualWordEdgeR n eps base) x l=
      matrixGridPath n (actualWordEdge n eps base) (rGrid x) (l.map reflStep):=by
  induction l generalizing x with
  | nil=>simp only [matrixGridPath,List.map_nil]
  | cons a l ih=>
    simp only [List.map_cons,matrixGridPath,actualWordEdge_reflect,ih,torusShift_reflect,←reflStep_vector]

theorem actualWordOrder_reflect (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (x:Grid n) (r:Alias):
    matrixOrderTransport n (actualWordEdgeR n eps base) x r=
      matrixOrderTransport n (actualWordEdge n eps base) (rGrid x) (reflAlias r):=by
  unfold matrixOrderTransport
  apply congrArg (fun M:ColorMat=>(1/24:ℂ) • M)
  apply Finset.sum_congr rfl
  intro σ _
  rw [matrixGridPath_reflect,orderedAxisWord_reflect]

end
end XuGap.NativeActualWordTransportReflection947
#print axioms XuGap.NativeActualWordTransportReflection947.actualWordEdge_reflect
#print axioms XuGap.NativeActualWordTransportReflection947.matrixGridPath_reflect
#print axioms XuGap.NativeActualWordTransportReflection947.actualWordOrder_reflect
