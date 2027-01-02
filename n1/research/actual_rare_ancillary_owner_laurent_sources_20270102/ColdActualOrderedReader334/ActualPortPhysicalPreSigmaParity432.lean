import ActualPortPhysicalGrassParitySpan432
/-! Actual native local PRE mixed fields are genuine parity
homogeneous exterior forms even when the interacting scalar
coefficients depend on the original raw U. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPhysicalGrassGenParity432(i:n):
    actualPortGrassGen432 i∈actualPortPhysicalParitySpan432 true:=by
  apply Submodule.subset_span
  exact ⟨[i],rfl,by simp [actualPortGrassWord432]⟩
theorem actualPortPhysicalGrassPairParity432(i j:n):
    actualPortGrassGen432 i*actualPortGrassGen432 j∈actualPortPhysicalParitySpan432 false:=by
  apply Submodule.subset_span
  exact ⟨[i,j],by simp,by simp [actualPortGrassWord432]⟩
theorem actualPortPhysicalPreLocalParity432 {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
    (V:TargetNativeGaugeField (N*2))(x:Site N)(l:ActualPortFieldLight432):
    actualPortPhysicalPreSigmaLocal432 V x l∈actualPortPhysicalParitySpan432 (actualPortFieldOdd432 l):=by
  cases l with
  | strength rho sigma a=>
    simp only [actualPortPhysicalPreSigmaLocal432,actualPortFieldOdd432]
    apply Submodule.sum_mem
    intro b hb
    exact Submodule.smul_mem _ _ (actualPortPhysicalGrassGenParity432 _)
  | bilinear upper=>
    simp only [actualPortPhysicalPreSigmaLocal432,actualPortFieldOdd432]
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.sum_mem
    intro b hb
    apply Submodule.sum_mem
    intro c hc
    exact Submodule.smul_mem _ _ (actualPortPhysicalGrassPairParity432 _ _)
theorem actualPortPhysicalPreMixedParity432 {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
    (V:TargetNativeGaugeField (N*2))(x:Site N)(l:ActualPortFieldLight432)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀l g,actualPortFieldOdd432 l≠actualPortFieldOdd432 g→Z l g=0):
    (∑g,Z l g • actualPortPhysicalPreSigmaLocal432 V x g)∈actualPortPhysicalParitySpan432 (actualPortFieldOdd432 l):=by
  apply Submodule.sum_mem
  intro g hg
  by_cases he:actualPortFieldOdd432 l=actualPortFieldOdd432 g
  · rw [he]
    exact Submodule.smul_mem _ _ (actualPortPhysicalPreLocalParity432 V x g)
  · rw [hZ l g he,zero_smul]
    exact Submodule.zero_mem _
end
end Paper
#print axioms Paper.actualPortPhysicalGrassGenParity432
#print axioms Paper.actualPortPhysicalGrassPairParity432
#print axioms Paper.actualPortPhysicalPreLocalParity432
#print axioms Paper.actualPortPhysicalPreMixedParity432
