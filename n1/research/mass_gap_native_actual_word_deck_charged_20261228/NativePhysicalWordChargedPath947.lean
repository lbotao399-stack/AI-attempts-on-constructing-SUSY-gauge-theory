import XuGap.NativePhysicalWordCharged947
namespace XuGap.NativePhysicalWordChargedPath947
noncomputable section
open scoped BigOperators
open XuGap.NativePhysicalWordCharged947 XuGap.NativePhysicalColorTensor947
open XuGap.ActualNativeFinitePath XuGap.ActualNativeOrderedTransport XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualMagneticSignedPaths XuGap.NativeDonorColorEntries947
open XuGap.NativePTransitions947 XuGap.ActualNativeSpinColorLift

abbrev Op:=PhysSC→L[ℂ]PhysSC

def Wedge {n:ℕ} (edge:Site n→Step→U) (x:Site n) (a:Step):Op:=colorLift (donorEntries (edge x a))
def Cedge {n:ℕ} (edge:Site n→Step→U) (x:Site n) (a:Step):Op:=physicalAdjoint (edge x a)

theorem path_word_charged (n:ℕ) (edge:Site n→Step→U) (x:Site n) (l:List Step):
    B*gridPath n (Wedge edge) x l=gridPath n (Cedge edge) x l*B:=by
  induction l generalizing x with
  | nil=>simp [gridPath]
  | cons a l ih=>
    change B*(Wedge edge x a*gridPath n (Wedge edge) (torusShift n x (stepVector a)) l)=
      (Cedge edge x a*gridPath n (Cedge edge) (torusShift n x (stepVector a)) l)*B
    have he:B*Wedge edge x a=Cedge edge x a*B:=B_actual_edge (edge x a)
    rw [←mul_assoc,he]
    rw [mul_assoc,ih,←mul_assoc]

theorem average_word_charged (n:ℕ) (edge:Site n→Step→U) (x:Site n) (r:Index):
    B*orderTransport n (Wedge edge) x r=orderTransport n (Cedge edge) x r*B:=by
  unfold orderTransport
  rw [←avgOrders_mul_left,←avgOrders_mul_right]
  congr 1
  funext σ
  exact path_word_charged n edge x (orderWord r σ)

end
end XuGap.NativePhysicalWordChargedPath947
#print axioms XuGap.NativePhysicalWordChargedPath947.path_word_charged
#print axioms XuGap.NativePhysicalWordChargedPath947.average_word_charged
