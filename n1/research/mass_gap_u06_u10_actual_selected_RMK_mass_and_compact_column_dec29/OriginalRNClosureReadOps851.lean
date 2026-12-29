import XuGap.OriginalRNClosureDenseIntegral851
namespace XuGap
noncomputable section
open Set MeasureTheory Topology Filter
variable {X Y:Type} [NormedRing X] [NormedAlgebra ℂ X] [CompleteSpace X]
 [NormedRing Y] [NormedAlgebra ℂ Y] [CompleteSpace Y]
 (B:ℕ→X) (R:closure (range B)→Y)

def OriginalRNReadEq851 (a:X) (b:Y):Prop:=
  ∃ h:a∈closure (range B),R ⟨a,h⟩=b

variable (hMul:∀ x y:closure (range B),(x:X)*(y:X)∈closure (range B))
 (hP:∀ x y:closure (range B),R ⟨(x:X)*(y:X),hMul x y⟩=R x*R y)
 (hAdd:∀ (x y:closure (range B)),(x:X)+(y:X)∈closure (range B))
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B))
 (hA:∀ x y:closure (range B),R ⟨(x:X)+(y:X),hAdd x y⟩=R x+R y)
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hSmul c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)

include hMul hP in
omit [NormedAlgebra ℂ X] [CompleteSpace X] [NormedAlgebra ℂ Y] [CompleteSpace Y] in
theorem originalRNReadEq_mul851 {a a':X} {b b':Y} (h:OriginalRNReadEq851 B R a b)
    (h':OriginalRNReadEq851 B R a' b'):
    OriginalRNReadEq851 B R (a*a') (b*b'):=by
  obtain ⟨ha,hb⟩:=h
  obtain ⟨ha',hb'⟩:=h'
  refine ⟨hMul ⟨a,ha⟩ ⟨a',ha'⟩,?_⟩
  exact (hP ⟨a,ha⟩ ⟨a',ha'⟩).trans (by rw [hb,hb'])

include hAdd hSmul hA hS hD in
theorem originalRNReadEq_tsum851 (a:ℕ→X) (b:ℕ→Y)
    (hs:Summable fun i=>‖a i‖) (h:∀ i,OriginalRNReadEq851 B R (a i) (b i)):
    OriginalRNReadEq851 B R (∑' i,a i) (∑' i,b i):=by
  let C:=originalRNClosedLinearSpace851 B hAdd hSmul
  letI:CompleteSpace C:=isClosed_closure.completeSpace_coe
  choose hm hr using h
  let A:ℕ→C:=fun i=>⟨a i,hm i⟩
  have hsA:Summable A:=Summable.of_norm_bounded _ hs (fun _=>le_rfl)
  have ha:((∑' i,A i:C):X)=∑' i,a i:=C.subtypeL.map_tsum hsA
  have hb:R ⟨((∑' i,A i:C):X),(∑' i,A i:C).property⟩=∑' i,b i:=by
    change originalRNClosedLinearMap851 B hAdd hSmul R hA hS hD (∑' i,A i)=_
    rw [(originalRNClosedLinearMap851 B hAdd hSmul R hA hS hD).map_tsum hsA]
    exact tsum_congr hr
  exact ⟨ha ▸ (∑' i,A i:C).property,by simpa only [ha] using hb⟩

#print axioms originalRNReadEq_mul851
#print axioms originalRNReadEq_tsum851
end
end XuGap
