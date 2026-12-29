import XuGap.OriginalRNClosureReadNorm851
namespace XuGap
noncomputable section
open Set Filter
variable {X Y:Type} [NormedRing X] [NormedAlgebra ℂ X] [NormedRing Y] [NormedAlgebra ℂ Y]
 (B:ℕ→X) (R:closure (range B)→Y)
 (hMul:∀ x y:closure (range B),(x:X)*(y:X)∈closure (range B))
 (hP:∀ x y:closure (range B),R ⟨(x:X)*(y:X),hMul x y⟩=R x*R y)
 (hAdd:∀ (x y:closure (range B)),(x:X)+(y:X)∈closure (range B))
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B))
 (hA:∀ x y:closure (range B),R ⟨(x:X)+(y:X),hAdd x y⟩=R x+R y)
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hSmul c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)

include hSmul hS in
theorem originalRNReadEq_scalarIdentity851 {a a':X} {b b':Y}
    (h:OriginalRNReadEq851 B R a b) (h':OriginalRNReadEq851 B R a' b') (e:ℂ)
    (he:a=e•a'):b=e•b':=by
  have h2:=originalRNReadEq_smul851 B R hSmul hS h' e
  rw [←he] at h2
  obtain ⟨ha,hb⟩:=h
  obtain ⟨ha',hb'⟩:=h2
  exact hb.symm.trans hb'

include hMul hP hSmul hS in
theorem originalRNReadEq_commuteScalar851 {a d:X} {b e:Y}
    (h:OriginalRNReadEq851 B R a b) (hd:OriginalRNReadEq851 B R d e) (z:ℂ)
    (he:a*d=z•(d*a)):b*e=z•(e*b):=
  originalRNReadEq_scalarIdentity851 B R hSmul hS
   (originalRNReadEq_mul851 B R hMul hP h hd)
   (originalRNReadEq_mul851 B R hMul hP hd h) z he

#print axioms originalRNReadEq_scalarIdentity851
#print axioms originalRNReadEq_commuteScalar851
end
end XuGap
