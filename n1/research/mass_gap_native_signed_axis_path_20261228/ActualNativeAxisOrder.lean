import XuGap.ActualMagneticPathTransport
import XuGap.ActualNativeTorusWeight
namespace XuGap.ActualNativeAxisOrder
noncomputable section
open scoped BigOperators
open XuGap.ActualMagneticPathTransport XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights

abbrev AxisOrder:=Equiv.Perm (Fin 4)

def axisRun (r:Index) (i:Fin 4):List Step:=
  List.replicate (r i).natAbs (i,decide (0≤r i))

def orderWord (r:Index) (σ:AxisOrder):List Step:=
  axisRun r (σ 0)++axisRun r (σ 1)++axisRun r (σ 2)++axisRun r (σ 3)

theorem axisRun_len (r:Index) (i:Fin 4):(axisRun r i).length=(r i).natAbs:=by simp [axisRun]

theorem axisRun_displacement (r:Index) (i:Fin 4):
    displacement stepVector (axisRun r i)=Pi.single i (r i):=by
  unfold displacement axisRun
  rw [List.map_replicate,List.sum_replicate]
  funext j
  by_cases hi:j=i
  · subst j
    by_cases h:0≤r i
    · simp [stepVector,h,Int.natAbs_of_nonneg h]
    · have hn:r i<0:=lt_of_not_ge h
      simp [stepVector,h,Int.natCast_natAbs,abs_of_neg hn]
  · simp [stepVector,hi,Pi.single_apply]

theorem displacement_append (l r:List Step):
    displacement stepVector (l++r)=displacement stepVector l+displacement stepVector r:=by
  simp [displacement,List.sum_append]

theorem orderWord_displacement (r:Index) (σ:AxisOrder):
    displacement stepVector (orderWord r σ)=r:=by
  simp only [orderWord,displacement_append,axisRun_displacement]
  change Pi.single (σ 0) (r (σ 0))+Pi.single (σ 1) (r (σ 1))+
    Pi.single (σ 2) (r (σ 2))+Pi.single (σ 3) (r (σ 3))=r
  have h:∑ i:Fin 4,Pi.single (σ i) (r (σ i))=r:=by
    rw [Equiv.sum_comp σ (fun i=>Pi.single i (r i))]
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq']
  simpa [Fin.sum_univ_four,add_assoc] using h

theorem orderWord_length (r:Index) (σ:AxisOrder):
    ((orderWord r σ).length:ℝ)=indexLength r:=by
  have h:∑ i:Fin 4,(r (σ i)).natAbs=indexNatLength r:=by
    unfold indexNatLength
    exact Equiv.sum_comp σ (fun i=>(r i).natAbs)
  have he:(orderWord r σ).length=indexNatLength r:=by
    simp only [orderWord,List.length_append,axisRun_len]
    simpa [Fin.sum_univ_four,add_assoc] using h
  rw [he,indexNatLength_cast]

theorem axisRun_zero (i:Fin 4):axisRun 0 i=[]:=by simp [axisRun]
theorem orderWord_zero (σ:AxisOrder):orderWord 0 σ=[]:=by simp [orderWord,axisRun_zero]

theorem axisRun_reverse (r:Index) (i:Fin 4):
    (axisRun r i).reverse.map opposite=axisRun (-r) i:=by
  unfold axisRun
  rw [List.reverse_replicate,List.map_replicate]
  simp only [Pi.neg_apply,Int.natAbs_neg]
  by_cases hz:r i=0
  · simp [hz]
  · by_cases hr:0≤r i
    · have hn:¬0≤-r i:=by omega
      simp [opposite,hr,hn]
      omega
    · have hn:0≤-r i:=by omega
      simp [opposite,hr,hn]
      omega

def reverseOrder (σ:AxisOrder):AxisOrder:=Fin.revPerm.trans σ

theorem reverseOrder_involutive (σ:AxisOrder):reverseOrder (reverseOrder σ)=σ:=by
  ext i
  simp [reverseOrder,Fin.revPerm]

def reverseOrderEquiv:AxisOrder≃AxisOrder where
  toFun:=reverseOrder
  invFun:=reverseOrder
  left_inv:=reverseOrder_involutive
  right_inv:=reverseOrder_involutive

theorem orderWord_reverse (r:Index) (σ:AxisOrder):
    (orderWord r σ).reverse.map opposite=orderWord (-r) (reverseOrder σ):=by
  simp only [orderWord,List.reverse_append,List.map_append,axisRun_reverse,reverseOrder,List.append_assoc]
  rfl

end
end XuGap.ActualNativeAxisOrder
#print axioms XuGap.ActualNativeAxisOrder.axisRun_len
#print axioms XuGap.ActualNativeAxisOrder.axisRun_displacement
#print axioms XuGap.ActualNativeAxisOrder.displacement_append
#print axioms XuGap.ActualNativeAxisOrder.orderWord_displacement
#print axioms XuGap.ActualNativeAxisOrder.orderWord_length
#print axioms XuGap.ActualNativeAxisOrder.axisRun_zero
#print axioms XuGap.ActualNativeAxisOrder.orderWord_zero
#print axioms XuGap.ActualNativeAxisOrder.axisRun_reverse
#print axioms XuGap.ActualNativeAxisOrder.reverseOrder_involutive
#print axioms XuGap.ActualNativeAxisOrder.orderWord_reverse
