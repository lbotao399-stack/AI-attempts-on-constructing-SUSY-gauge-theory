import ActualPortGrassmannCongruence432
import ActualPortBerezinCovariance432
import ActualPortAuxPhysicalMarkedWord432

/-! Native full Gaussian shear, exactly the physical sigma=lambda+xi
change of variables; determinant one, no rank assumption. The same
pre-shear local sigma polynomial is carried to the complete literal
physical post-shear marked word. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

def actualPortAuxFullShear432 : Op (n⊕n):=fromBlocks 1 1 0 1
def actualPortAuxPreKernel432(A B:Op n):Op (n⊕n):=fromBlocks (-A) A A (B-A)

theorem actualPortAuxFullShearKernel432(A B:Op n):
    (actualPortAuxFullShear432 (n:=n))ᵀ*actualPortAuxPreKernel432 A B*
      actualPortAuxFullShear432=fromBlocks (-A) 0 0 B:=by
  unfold actualPortAuxFullShear432 actualPortAuxPreKernel432
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add,neg_add_cancel]
  congr 1 <;> noncomm_ring

theorem actualPortAuxFullShearDet432:det (actualPortAuxFullShear432 (n:=n))=1:=by
  simp [actualPortAuxFullShear432,det_fromBlocks_zero₂₁]

def actualPortAuxFullShearAlg432:actualPortGrass432 (n⊕n)→ₐ[ℂ]actualPortGrass432 (n⊕n):=
  ExteriorAlgebra.map ((actualPortAuxFullShear432 (n:=n))ᵀ).toLin'

theorem actualPortAuxFullShearGen432(i:n):
    actualPortAuxFullShearAlg432 (actualPortGrassGen432 (Sum.inl i:n⊕n))=
      actualPortAuxSigmaNativeCore432 i:=by
  unfold actualPortAuxFullShearAlg432 actualPortAuxSigmaNativeCore432
  -- Derive directly in the native exterior functor, avoiding any
  -- choice of constituent DecEq on the sum coordinate.
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  rw [←map_add]
  congr 1
  funext j
  cases j with
  | inl j=>
    by_cases h:i=j <;> simp [actualPortAuxFullShear432,Matrix.toLin'_apply,Matrix.one_apply,Pi.single_apply,h,eq_comm]
  | inr j=>
    by_cases h:i=j <;> simp [actualPortAuxFullShear432,Matrix.toLin'_apply,Matrix.one_apply,Pi.single_apply,h,eq_comm]

theorem actualPortAuxFullShearIntegral432(A B:Op n)(O:actualPortGrass432 (n⊕n)):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 A B)*O)=
      actualPortAuxEvalNativeCore432 A B (actualPortAuxFullShearAlg432 O):=by
  let S:Op (n⊕n):=actualPortAuxFullShear432
  have hg:=actualPortGrassMapGaussian432 Sᵀ (actualPortAuxPreKernel432 A B)
  rw [transpose_transpose,actualPortAuxFullShearKernel432] at hg
  unfold actualPortAuxEvalNativeCore432 actualPortAuxFullShearAlg432
  rw [←hg]
  change actualPortBerezinLight432 _=
    actualPortBerezinLight432
      (ExteriorAlgebra.map (Sᵀ).toLin' (actualPortGrassGaussian432 (actualPortAuxPreKernel432 A B))*
        ExteriorAlgebra.map (Sᵀ).toLin' O)
  rw [←map_mul,actualPortBerezinMapApply432,LinearMap.det_toLin',det_transpose]
  rw [show det S=1 from actualPortAuxFullShearDet432,one_mul]

end
noncomputable section
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]

def actualPortAuxPreLocal432(V:TargetNativeGaugeField (N*2))(x:Site N):ActualPortFieldLight432→AuxG432 N
  | .bilinear u=>∑ α,∑ β,∑ a:Fin 3,
    actualPortBilinearSpin432 u α β •
      (actualPortGrassGen432 (Sum.inl (x,α,a))*actualPortGrassGen432 (Sum.inl (x,β,a)))
  | .strength ρ σ α=>∑ a:Fin 3,actualPortTargetStrengthLight432 V x ρ σ a • actualPortGrassGen432 (Sum.inl (x,α,a))

def actualPortAuxPreWord432(V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):AuxG432 N:=
  (w.map fun e=>∑ m,Z e.2 m • actualPortAuxPreLocal432 V e.1 m).prod

theorem actualPortAuxFullShearLocal432(V:TargetNativeGaugeField (N*2))(x:Site N)(l:ActualPortFieldLight432):
    actualPortAuxFullShearAlg432 (actualPortAuxPreLocal432 V x l)=actualPortAuxRawLocal432 V x l:=by
  cases l with
  | bilinear u=>
    unfold actualPortAuxPreLocal432 actualPortAuxRawLocal432 actualPortAuxRawBilinear432
    simp only [map_sum,map_smul,map_mul,actualPortAuxFullShearGen432]
  | strength ρ σ α=>
    unfold actualPortAuxPreLocal432 actualPortAuxRawLocal432
    simp only [map_sum,map_smul,actualPortAuxFullShearGen432]

theorem actualPortAuxFullShearWord432(V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    actualPortAuxFullShearAlg432 (actualPortAuxPreWord432 V Z w)=
      (w.map fun e=>actualPortAuxRawMixed432 V Z e.1 e.2).prod:=by
  unfold actualPortAuxPreWord432
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,ih,map_sum,map_smul,actualPortAuxFullShearLocal432,
      actualPortAuxRawMixed432]

end
end Paper
#print axioms Paper.actualPortAuxFullShearKernel432
#print axioms Paper.actualPortAuxFullShearGen432
#print axioms Paper.actualPortAuxFullShearIntegral432
#print axioms Paper.actualPortAuxFullShearWord432
