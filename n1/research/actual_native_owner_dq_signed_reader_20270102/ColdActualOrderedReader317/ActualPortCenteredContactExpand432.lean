import ActualPortAuxBlockGaussianProduct432
import ActualPortMarkedShiftWords432
import ActualPortAuxContactNativeCore432
/-! Ordered whole-word expansion of a·lambda+b·xi with one shared
auxiliary copy. Occurrence multiplicities retained. Terms are
collected as signed first-copy word followed by second-copy word,
with every cross inversion accounted exactly. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

structure ActualPortCenteredSplitTerm432(n:Type*) where
  c:ℂ
  l:List n
  r:List n

def actualPortCenteredSplitL432(a:ℂ)(i:n)(t:ActualPortCenteredSplitTerm432 n):ActualPortCenteredSplitTerm432 n:=
  ⟨a*t.c,i::t.l,t.r⟩
def actualPortCenteredSplitR432(b:ℂ)(i:n)(t:ActualPortCenteredSplitTerm432 n):ActualPortCenteredSplitTerm432 n:=
  ⟨b*t.c*(-1:ℂ)^t.l.length,t.l,i::t.r⟩

def actualPortCenteredSplitExpand432(a b:ℂ):List n→List (ActualPortCenteredSplitTerm432 n)
  | []=>[⟨1,[],[]⟩]
  | i::l=>(actualPortCenteredSplitExpand432 a b l).map (actualPortCenteredSplitL432 a i)++
      (actualPortCenteredSplitExpand432 a b l).map (actualPortCenteredSplitR432 b i)

def actualPortCenteredSplitEval432(t:ActualPortCenteredSplitTerm432 n):actualPortGrass432 (n⊕n):=
  t.c • (actualPortAuxFirstAlg432 (actualPortGrassWord432 t.l)*
    actualPortAuxSecondAlg432 (actualPortGrassWord432 t.r))

theorem actualPortCenteredFirstWord432(l:List n):
    actualPortAuxFirstAlg432 (actualPortGrassWord432 l)=actualPortAuxWord432 (l.map Sum.inl):=by
  induction l with
  | nil=>simp [actualPortGrassWord432,actualPortAuxWord432]
  | cons i l ih=>
    simp only [actualPortGrassWord432,List.map_cons,List.prod_cons,map_mul,actualPortAuxFirstGen432]
    change actualPortGrassGen432 (Sum.inl i)*actualPortAuxFirstAlg432 (actualPortGrassWord432 l)=_
    rw [ih]
    rfl

theorem actualPortCenteredSplitEvalL432(a:ℂ)(i:n)(t:ActualPortCenteredSplitTerm432 n):
    actualPortCenteredSplitEval432 (actualPortCenteredSplitL432 a i t)=
      (a • actualPortGrassGen432 (Sum.inl i))*actualPortCenteredSplitEval432 t:=by
  unfold actualPortCenteredSplitEval432 actualPortCenteredSplitL432
  simp only [actualPortGrassWord432,List.map_cons,List.prod_cons,map_mul,actualPortAuxFirstGen432]
  simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,mul_comm]

theorem actualPortCenteredSecondBeforeFirst432(i:n)(l:List n):
    actualPortGrassGen432 (Sum.inr i)*actualPortAuxFirstAlg432 (actualPortGrassWord432 l)=
      (-1:ℂ)^l.length • (actualPortAuxFirstAlg432 (actualPortGrassWord432 l)*
      actualPortGrassGen432 (Sum.inr i)):=by
  rw [actualPortCenteredFirstWord432]
  have h:=actualPortAuxWordSwap432 (Sum.inr i:n⊕n) (l.map Sum.inl)
  rw [List.length_map] at h
  have hs:(-1:ℂ)^l.length*(-1:ℂ)^l.length=1:=by
    rw [←pow_two,←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [h,smul_smul,hs,one_smul]

theorem actualPortCenteredSplitEvalR432(b:ℂ)(i:n)(t:ActualPortCenteredSplitTerm432 n):
    actualPortCenteredSplitEval432 (actualPortCenteredSplitR432 b i t)=
      (b • actualPortGrassGen432 (Sum.inr i))*actualPortCenteredSplitEval432 t:=by
  unfold actualPortCenteredSplitEval432 actualPortCenteredSplitR432
  simp only [actualPortGrassWord432,List.map_cons,List.prod_cons,map_mul,actualPortAuxSecondGen432]
  change _=(b • actualPortGrassGen432 (Sum.inr i))*
    (t.c • (actualPortAuxFirstAlg432 (actualPortGrassWord432 t.l)*
      actualPortAuxSecondAlg432 (actualPortGrassWord432 t.r)))
  let A:=actualPortAuxFirstAlg432 (actualPortGrassWord432 t.l)
  let B:=actualPortAuxSecondAlg432 (actualPortGrassWord432 t.r)
  let X:=actualPortGrassGen432 (Sum.inr i:n⊕n)
  have hs:X*A=(-1:ℂ)^t.l.length • (A*X):=actualPortCenteredSecondBeforeFirst432 i t.l
  change (b*t.c*(-1:ℂ)^t.l.length) • (A*(X*B))=(b • X)*(t.c • (A*B))
  calc
    _=(b*t.c) • (((-1:ℂ)^t.l.length • (A*X))*B):=by
      simp [smul_mul_assoc,smul_smul,mul_assoc]
    _=(b*t.c) • ((X*A)*B):=by rw [←hs]
    _=_:=by simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,mul_comm]

theorem actualPortCenteredSplitExpandEval432(a b:ℂ)(l:List n):
    ((actualPortCenteredSplitExpand432 a b l).map actualPortCenteredSplitEval432).sum=
      (l.map fun i=>a • actualPortGrassGen432 (Sum.inl i)+b • actualPortGrassGen432 (Sum.inr i)).prod:=by
  induction l with
  | nil=>simp [actualPortCenteredSplitExpand432,actualPortCenteredSplitEval432,actualPortGrassWord432]
  | cons i l ih=>
    simp only [actualPortCenteredSplitExpand432,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      actualPortCenteredSplitEvalL432,actualPortCenteredSplitEvalR432,List.map_cons,List.prod_cons]
    rw [actualPortListMulMapSum432,actualPortListMulMapSum432,ih,←add_mul]

end
end Paper
#print axioms Paper.actualPortCenteredFirstWord432
#print axioms Paper.actualPortCenteredSplitEvalL432
#print axioms Paper.actualPortCenteredSecondBeforeFirst432
#print axioms Paper.actualPortCenteredSplitEvalR432
#print axioms Paper.actualPortCenteredSplitExpandEval432
