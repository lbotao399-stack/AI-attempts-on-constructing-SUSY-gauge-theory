import ActualPortAuxFullShear432
import ActualPortCenteredContactMap432
import ActualPortCenteredContactPastSupport432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
/-! Full actual PRE algebra on arbitrary exterior polynomial,
not only separated local products. Swap the two true variables,
whose fixed determinant is nonzero and independent of U; then
the already strict shared auxiliary contact contracts the second
copy. The surviving first copy is the actual ordinary lambda.
No division by a physical fibre. -/
namespace Paper
open YM YM.CF Matrix Finset Module
noncomputable section
set_option maxHeartbeats 1100000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

def actualPortAuxCopySwap432 : Op (n⊕n):=fromBlocks 0 1 1 0
theorem actualPortAuxCopySwapSquare432:
    (actualPortAuxCopySwap432 (n:=n)) * actualPortAuxCopySwap432=1:=by
  unfold actualPortAuxCopySwap432
  rw [fromBlocks_multiply]
  simp
theorem actualPortAuxCopySwapDet432:
    (actualPortAuxCopySwap432 (n:=n)).det≠0:=by
  intro h
  have h1:=congrArg Matrix.det (actualPortAuxCopySwapSquare432 (n:=n))
  rw [det_mul,h,zero_mul,det_one] at h1
  exact zero_ne_one h1
theorem actualPortAuxCopySwapKernel432(A B:Op n):
    (actualPortAuxCopySwap432 (n:=n))*fromBlocks A 0 0 B*
      (actualPortAuxCopySwap432 (n:=n))ᵀ=fromBlocks B 0 0 A:=by
  unfold actualPortAuxCopySwap432
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp
theorem actualPortAuxCopySwapGen432(i:n⊕n):
    ExteriorAlgebra.map (actualPortAuxCopySwap432 (n:=n)).toLin' (actualPortGrassGen432 i)=
      actualPortGrassGen432 (Sum.swap i):=by
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  cases i <;>cases j <;>simp [actualPortAuxCopySwap432,Matrix.toLin'_apply,Matrix.mulVec_single_one,Pi.single_apply,Matrix.one_apply,eq_comm]
theorem actualPortAuxSwapSigmaWord432(l:List n):
    ExteriorAlgebra.map (actualPortAuxCopySwap432 (n:=n)).toLin'
      (actualPortAuxFullShearAlg432 (actualPortAuxFirstAlg432 (actualPortGrassWord432 l)))=
      (l.map fun i=>(1:ℂ) • actualPortGrassGen432 (Sum.inl i:n⊕n)+(1:ℂ) • actualPortGrassGen432 (Sum.inr i:n⊕n)).prod:=by
  induction l with
  | nil=>simp [actualPortGrassWord432]
  | cons i l ih=>
    simp only [actualPortGrassWord432,List.map_cons,List.prod_cons,map_mul,actualPortAuxFirstGen432] at ih ⊢
    rw [actualPortAuxFullShearGen432,ih]
    simp [actualPortAuxSigmaNativeCore432,map_add,actualPortAuxCopySwapGen432,add_comm]
theorem actualPortAuxWholeContactWordIntegral432(C B:Op n)
    (hC:actualPortBerezinLight432 (actualPortGrassGaussian432 (-C))≠0)(l:List n):
    (actualPortAuxCopySwap432 (n:=n)).det*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C B)*
        actualPortAuxFirstAlg432 (actualPortGrassWord432 l))=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
       actualPortBerezinLight432 (actualPortGrassGaussian432 (-C)))*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B*actualPortCenteredContactMap432 (-C) 1 1 l):=by
  rw [actualPortAuxFullShearIntegral432]
  unfold actualPortAuxEvalNativeCore432
  rw [←LinearMap.det_toLin',←actualPortBerezinMapApply432,map_mul]
  have hg := actualPortGrassMapGaussian432 (actualPortAuxCopySwap432 (n:=n))
    (fromBlocks (-C) 0 0 B)
  rw [actualPortAuxCopySwapKernel432] at hg
  change actualPortBerezinLight432
      (ExteriorAlgebra.map (actualPortAuxCopySwap432 (n:=n)).toLin'
        (actualPortGrassGaussian432 (fromBlocks (-C) 0 0 B)) *
       ExteriorAlgebra.map (actualPortAuxCopySwap432 (n:=n)).toLin'
        (actualPortAuxFullShearAlg432 (actualPortAuxFirstAlg432 (actualPortGrassWord432 l))))=_
  have hs:=actualPortAuxSwapSigmaWord432 l
  calc
    _=actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks B 0 0 (-C))*
      (l.map fun i=>(1:ℂ) • actualPortGrassGen432 (Sum.inl i:n⊕n)+(1:ℂ) • actualPortGrassGen432 (Sum.inr i:n⊕n)).prod):=by
        exact congrArg actualPortBerezinLight432 (congrArg₂ (·*·) hg hs)
    _=_:=actualPortCenteredContactWordIntegral432 B (-C) hC 1 1 l

def actualPortContactBasisWord432(s:Finset n):List n:=
  List.ofFn (Set.powersetCard.ofFinEmbEquiv.symm (⟨s,rfl⟩:Set.powersetCard n s.card))
theorem actualPortContactBasisWordEq432(s:Finset n):
    (Pi.basisFun ℂ n).ExteriorAlgebra s=actualPortGrassWord432 (actualPortContactBasisWord432 s):=by
  rw [ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ n) rfl]
  change ExteriorAlgebra.ιMulti ℂ s.card ((Pi.basisFun ℂ n) ∘ Set.powersetCard.ofFinEmbEquiv.symm (⟨s,rfl⟩:Set.powersetCard n s.card))=_
  rw [ExteriorAlgebra.ιMulti_apply]
  simp [actualPortGrassWord432,actualPortContactBasisWord432,List.map_ofFn,Pi.basisFun_apply,Function.comp_def,actualPortGrassGen432]
def actualPortAuxWholeContactPoly432(A:Op n)(O:actualPortGrass432 n):actualPortGrass432 n:=
  ∑s:Finset n,((Pi.basisFun ℂ n).ExteriorAlgebra.repr O s) •
    actualPortCenteredContactMap432 A 1 1 (actualPortContactBasisWord432 s)
theorem actualPortAuxWholeContactPolyIntegral432(C B:Op n)
    (hC:actualPortBerezinLight432 (actualPortGrassGaussian432 (-C))≠0)(O:actualPortGrass432 n):
    (actualPortAuxCopySwap432 (n:=n)).det*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C B)*
        actualPortAuxFirstAlg432 O)=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
       actualPortBerezinLight432 (actualPortGrassGaussian432 (-C)))*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B*actualPortAuxWholeContactPoly432 (-C) O):=by
  let e:Module.Basis (Finset n) ℂ (actualPortGrass432 n):=(Pi.basisFun ℂ n).ExteriorAlgebra
  have h:O=∑s:Finset n,(e.repr O s) • actualPortGrassWord432 (actualPortContactBasisWord432 s):=by
    simp_rw [←actualPortContactBasisWordEq432]
    exact (e.sum_repr O).symm
  nth_rw 1 [h]
  unfold actualPortAuxWholeContactPoly432
  simp only [map_sum,map_smul,Finset.mul_sum,mul_smul_comm,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have hs:=actualPortAuxWholeContactWordIntegral432 C B hC (actualPortContactBasisWord432 s)
  calc
    _=e.repr O s*((actualPortAuxCopySwap432 (n:=n)).det*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C B)*
        actualPortAuxFirstAlg432 (actualPortGrassWord432 (actualPortContactBasisWord432 s)))) :=by ring
    _=_:=by rw [hs];dsimp only [e];ring
end
end Paper
#print axioms Paper.actualPortAuxCopySwapDet432
#print axioms Paper.actualPortAuxWholeContactWordIntegral432
#print axioms Paper.actualPortContactBasisWordEq432
#print axioms Paper.actualPortAuxWholeContactPolyIntegral432
